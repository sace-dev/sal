//! Pure, zero-heap hardware float intrinsics shared by the checker, `sal-mir` and every backend:
//! Tier 1 exact IEEE-754 operations (`f32Sqrt`, `f64Abs`, `f32Floor`, `f64Min`, ...), Tier 2
//! libm transcendentals (`f32Sin`, `f64Exp`, `f32Atan2`, `f64Pow`, ...) and the WGSL-only
//! texture sample (`gpuSampleR` / `G` / `B` / `A`). All are `effects none`. `f64*` needs a
//! target with 64-bit scalars (its `Float64` operands); `gpuSample*` lowers only on GPU targets.

/// One float intrinsic operation; the operand width comes from the call's `Float32` / `Float64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatOp {
    Sqrt,
    Abs,
    Floor,
    Ceil,
    Trunc,
    Min,
    Max,
    Sin,
    Cos,
    Tan,
    Exp,
    Ln,
    Atan2,
    Pow,
    SampleR,
    SampleG,
    SampleB,
    SampleA,
}

impl FloatOp {
    /// Every operation: the 14 `f32*` / `f64*` math ops, then the 4 texture-sample channels.
    pub const ALL: [Self; 18] = [
        Self::Sqrt, Self::Abs, Self::Floor, Self::Ceil, Self::Trunc, Self::Min, Self::Max,
        Self::Sin, Self::Cos, Self::Tan, Self::Exp, Self::Ln, Self::Atan2, Self::Pow,
        Self::SampleR, Self::SampleG, Self::SampleB, Self::SampleA,
    ];

    /// Number of operands (`Min`, `Max`, `Atan2`, `Pow` and the samples' `(u, v)` take two).
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Min | Self::Max | Self::Atan2 | Self::Pow => 2,
            _ if self.is_gpu_sample() => 2,
            _ => 1,
        }
    }

    /// Tier 1: exactly rounded IEEE-754 operations (single hardware instructions everywhere).
    #[must_use]
    pub const fn is_exact(self) -> bool {
        matches!(self, Self::Sqrt | Self::Abs | Self::Floor | Self::Ceil | Self::Trunc | Self::Min | Self::Max)
    }

    /// A `gpuSample*` texture read (GPU targets only).
    #[must_use]
    pub const fn is_gpu_sample(self) -> bool {
        matches!(self, Self::SampleR | Self::SampleG | Self::SampleB | Self::SampleA)
    }

    /// The name stem after `f32` / `f64` (`Sqrt`), or after `gpuSample` (`R`).
    #[must_use]
    pub const fn stem(self) -> &'static str {
        match self {
            Self::Sqrt => "Sqrt",
            Self::Abs => "Abs",
            Self::Floor => "Floor",
            Self::Ceil => "Ceil",
            Self::Trunc => "Trunc",
            Self::Min => "Min",
            Self::Max => "Max",
            Self::Sin => "Sin",
            Self::Cos => "Cos",
            Self::Tan => "Tan",
            Self::Exp => "Exp",
            Self::Ln => "Ln",
            Self::Atan2 => "Atan2",
            Self::Pow => "Pow",
            Self::SampleR => "R",
            Self::SampleG => "G",
            Self::SampleB => "B",
            Self::SampleA => "A",
        }
    }

    /// The C `<math.h>` `double` function (`sqrt`, `fabs`, `fmin`, `log`); append `f` for `float`.
    /// Empty for the texture samples.
    #[must_use]
    pub const fn libm(self) -> &'static str {
        match self {
            Self::Sqrt => "sqrt",
            Self::Abs => "fabs",
            Self::Floor => "floor",
            Self::Ceil => "ceil",
            Self::Trunc => "trunc",
            Self::Min => "fmin",
            Self::Max => "fmax",
            Self::Sin => "sin",
            Self::Cos => "cos",
            Self::Tan => "tan",
            Self::Exp => "exp",
            Self::Ln => "log",
            Self::Atan2 => "atan2",
            Self::Pow => "pow",
            Self::SampleR | Self::SampleG | Self::SampleB | Self::SampleA => "",
        }
    }

    /// The WGSL vector swizzle of a texture sample (`r`).
    #[must_use]
    pub const fn channel(self) -> Option<&'static str> {
        match self {
            Self::SampleR => Some("r"),
            Self::SampleG => Some("g"),
            Self::SampleB => Some("b"),
            Self::SampleA => Some("a"),
            _ => None,
        }
    }

    /// Reference `Float64` semantics (`b` is ignored by unary ops); a texture sample reads 0.
    #[must_use]
    pub fn eval_f64(self, a: f64, b: f64) -> f64 {
        match self {
            Self::Sqrt => a.sqrt(),
            Self::Abs => a.abs(),
            Self::Floor => a.floor(),
            Self::Ceil => a.ceil(),
            Self::Trunc => a.trunc(),
            Self::Min => a.min(b),
            Self::Max => a.max(b),
            Self::Sin => a.sin(),
            Self::Cos => a.cos(),
            Self::Tan => a.tan(),
            Self::Exp => a.exp(),
            Self::Ln => a.ln(),
            Self::Atan2 => a.atan2(b),
            Self::Pow => a.powf(b),
            Self::SampleR | Self::SampleG | Self::SampleB | Self::SampleA => 0.0,
        }
    }

    /// Reference `Float32` semantics (`b` is ignored by unary ops); a texture sample reads 0.
    #[must_use]
    pub fn eval_f32(self, a: f32, b: f32) -> f32 {
        match self {
            Self::Sqrt => a.sqrt(),
            Self::Abs => a.abs(),
            Self::Floor => a.floor(),
            Self::Ceil => a.ceil(),
            Self::Trunc => a.trunc(),
            Self::Min => a.min(b),
            Self::Max => a.max(b),
            Self::Sin => a.sin(),
            Self::Cos => a.cos(),
            Self::Tan => a.tan(),
            Self::Exp => a.exp(),
            Self::Ln => a.ln(),
            Self::Atan2 => a.atan2(b),
            Self::Pow => a.powf(b),
            Self::SampleR | Self::SampleG | Self::SampleB | Self::SampleA => 0.0,
        }
    }
}

/// A float intrinsic call name resolved to its operation and operand width.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FloatMathSpec {
    pub op: FloatOp,
    /// `Float64` operands and result (`f64*`); `false` for `f32*` and `gpuSample*`.
    pub wide: bool,
}

impl FloatMathSpec {
    /// The SAL operand and result type (`Float32` / `Float64`).
    #[must_use]
    pub const fn ty(self) -> &'static str {
        if self.wide { "Float64" } else { "Float32" }
    }
}

/// Resolve `f32Sqrt` / `f64Pow` / `gpuSampleR` (and the rest) to its spec.
#[must_use]
pub fn float_math(name: &str) -> Option<FloatMathSpec> {
    if let Some(ch) = name.strip_prefix("gpuSample") {
        return FloatOp::ALL.into_iter().find(|op| op.is_gpu_sample() && op.stem() == ch).map(|op| FloatMathSpec { op, wide: false });
    }
    let (wide, stem) = match name.split_at_checked(3) {
        Some(("f32", stem)) => (false, stem),
        Some(("f64", stem)) => (true, stem),
        _ => return None,
    };
    FloatOp::ALL.into_iter().find(|op| !op.is_gpu_sample() && op.stem() == stem).map(|op| FloatMathSpec { op, wide })
}

/// `name` is a float intrinsic builtin.
#[must_use]
pub fn is_float_math(name: &str) -> bool {
    float_math(name).is_some()
}

/// Every float intrinsic name: the 28 `f32*` / `f64*` math builtins, then the 4 `gpuSample*`.
#[must_use]
pub fn float_math_names() -> Vec<String> {
    let math = FloatOp::ALL.into_iter().filter(|op| !op.is_gpu_sample());
    let scalar = ["f32", "f64"].into_iter().flat_map(|w| math.clone().map(move |op| format!("{w}{}", op.stem())));
    let samples = FloatOp::ALL.into_iter().filter(|op| op.is_gpu_sample()).map(|op| format!("gpuSample{}", op.stem()));
    scalar.chain(samples).collect()
}

#[cfg(test)]
mod tests {
    use super::{FloatOp, float_math, float_math_names, is_float_math};

    #[test]
    fn every_name_round_trips() {
        let names = float_math_names();
        assert_eq!(names.len(), 32);
        for name in &names {
            let spec = float_math(name);
            assert!(spec.is_some(), "{name}");
        }
        assert_eq!(float_math("f64Ln").map(|s| (s.op, s.wide, s.ty())), Some((FloatOp::Ln, true, "Float64")));
        assert_eq!(float_math("gpuSampleA").map(|s| (s.op, s.wide)), Some((FloatOp::SampleA, false)));
        assert!(!is_float_math("f32SampleR") && !is_float_math("gpuSampleSqrt") && !is_float_math("f16Sqrt"));
        assert!(!is_float_math("f32") && !is_float_math("sqrt"));
        assert_eq!(FloatOp::Atan2.eval_f64(1.0, 1.0), std::f64::consts::FRAC_PI_4);
        assert_eq!(FloatOp::Sqrt.eval_f32(9.0, 0.0), 3.0);
        assert!(FloatOp::ALL.iter().filter(|op| op.is_exact()).count() == 7);
    }
}
