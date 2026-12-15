//! Check range reasoning independently of the concrete bit-vector encoding.

mod common;

use sal_core::IntWidth;
use sal_mir::fir::SiteKind;
use sal_prove::smt::EncoderBugs;
use sal_prove::smt::diffcheck::differential_check;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::pool::{SolverKind, detect_solver, process_spawner};
use sal_prove::smt::vc::encode_owner;
use sal_prove::smt::worker::{SolverAnswer, SolverWorker};
use std::time::Duration;

const SRC: &str = "
law narrow(x: Int8)
  ensures leadingZeros(x) >= 0
end
law narrowHigh(x: Int8)
  ensures leadingZeros(x) <= 8
end
law narrowTail(x: UInt16)
  ensures trailingZeros(x) >= 0
end
law tailHigh(x: UInt16)
  ensures trailingZeros(x) <= 16
end
law headBound(x: Int64)
  ensures leadingZeros(x) <= 64
end
law tailBound(x: UInt64)
  ensures trailingZeros(x) <= 64
end
law atZero(x: Int)
  ensures leadingZeros(0) == 64 and trailingZeros(0) == 64
end
law wrong(x: Int64)
  ensures leadingZeros(x) < 64
end
law negative(x: Int32)
  ensures x >= 0 or leadingZeros(x) == 0
end
law odd(x: UInt8)
  ensures (x & 1) == 0 or trailingZeros(x) == 0
end
";

#[test]
fn tier0_uses_inclusive_width_bounds() {
    let fir = common::fir_of(SRC);
    for name in ["narrow", "narrowHigh", "tailHigh", "narrowTail", "headBound", "tailBound", "wrong"] {
        assert_eq!(common::tier0_proved(&fir, name, SiteKind::Ensures), vec![name != "wrong"], "{name}");
    }
}

#[test]
fn bitvector_counts_agree_with_fir() {
    let fir = common::fir_of(SRC);
    for (name, w) in [("negative", IntWidth::Int32), ("odd", IntWidth::UInt8), ("wrong", IntWidth::Int64)] {
        let (bad, compared) = differential_check(&fir, name, &BvDialect, EncoderBugs::default(), &common::width_edges(w)).expect("encode");
        assert!(bad.is_empty() && compared > 0, "{name}: {bad:?} ({compared} compared)");
    }
}

#[test]
fn z3_checks_even_the_bounds_discharged_by_tier0() {
    let Some(info) = detect_solver(SolverKind::Z3) else {
        eprintln!("skipping live solver: no z3");
        return;
    };
    let fir = common::fir_of(SRC);
    let preamble = info.kind.preamble() + "(set-logic QF_ABV)\n";
    let mut worker = SolverWorker::new(process_spawner(&info), preamble, Duration::from_secs(10));
    for name in ["atZero", "headBound", "tailBound", "negative", "odd", "wrong"] {
        let queries = encode_owner(&fir, name, &BvDialect, EncoderBugs::default()).expect("encode");
        assert_eq!(queries.len(), 1, "{name}");
        let answer = worker.check(&queries[0]);
        if name == "wrong" {
            assert!(matches!(answer, SolverAnswer::Sat(Some(_))), "{answer:?}");
        } else {
            assert_eq!(answer, SolverAnswer::Unsat, "{name}");
        }
    }
}
