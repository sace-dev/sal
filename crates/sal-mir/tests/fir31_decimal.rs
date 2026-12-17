//! `FIR` 3.1 `Decimal`: literals lower to exact normalized `(mantissa, scale)` pairs, `+ - *` and
//! negation carry their `AddOverflow` / `SubOverflow` / `MulOverflow` / `NegOverflow` checks at the
//! sites `SiteNumbering` assigns, comparisons are by value, the canonical print (the proof-cache
//! key) spells every `Decimal` operation, and what `FIR` cannot model exactly fails closed.

mod common;

use common::check_sal;
use sal_mir::fir::{FirError, FirExpr, FirLit, FirModule, SiteKind, dec_fixed_text, dec_from_fixed_text, lower_fir_fn, lower_module_to_fir, print_fir_fn};
use sal_mir::spec::lower_module_to_spec_mir;

const LEDGER: &str = r"
record Account
  balance: Decimal
  fees: Decimal
end

function deposit(acct: Account, amount: Decimal) returns Account
 requires amount > 0.00 and amount <= 50000.00
 ensures result.balance == acct.balance + amount
 return Account(balance: acct.balance + amount, fees: acct.fees)
end

function charge(balance: Decimal, units: Int32) returns Decimal
 let rate: Decimal = 0.0250
 return balance - (units as Decimal) * rate
end

function negate(x: Decimal) returns Decimal
 return -x
end
";

const UNSUPPORTED: &str = r"
function truncate(x: Decimal) returns Int
 return x as Int
end

function fromFloat(f: Float64) returns Decimal
 return f as Decimal
end
";

fn fir(src: &str) -> FirModule {
    lower_module_to_fir(&check_sal(src), None).unwrap_or_else(|e| panic!("FIR: {e}"))
}

fn print_named(m: &FirModule, name: &str) -> String {
    print_fir_fn(m, m.function(name).unwrap_or_else(|| panic!("no FIR fn `{name}`")))
}

fn lits(e: &FirExpr, out: &mut Vec<(i128, u8)>) {
    if let FirExpr::Lit(FirLit::Dec(m, s)) = e {
        out.push((*m, *s));
    }
    e.for_each_child(&mut |child| lits(child, out));
}

#[test]
fn decimal_arithmetic_lowers_with_exact_checks() {
    let m = fir(LEDGER);
    let deposit = print_named(&m, "deposit");
    assert!(deposit.contains("decaddok") && deposit.contains("decadd"), "{deposit}");
    assert!(deposit.contains("deccmp.gt") && deposit.contains("deccmp.le") && deposit.contains("deccmp.eq"), "{deposit}");
    let charge = print_named(&m, "charge");
    for op in ["decfromint.int32", "decmulok", "decmul", "decsubok", "decsub", "25e-3:Decimal"] {
        assert!(charge.contains(op), "`{op}` in\n{charge}");
    }
    assert!(print_named(&m, "negate").contains("decneg"));
    let kinds = |name: &str| m.function(name).expect("fn").sites.iter().map(|s| s.kind).collect::<Vec<_>>();
    assert_eq!(kinds("charge"), [SiteKind::MulOverflow, SiteKind::SubOverflow]);
    assert_eq!(kinds("negate"), [SiteKind::NegOverflow]);
    assert!(kinds("deposit").contains(&SiteKind::AddOverflow));
    let f = m.function("charge").expect("charge");
    let mut found = Vec::new();
    lits(&f.body, &mut found);
    assert_eq!(found, [(25, 3)], "`0.0250` is normalized");
    assert_eq!(print_named(&fir(LEDGER), "charge"), charge, "the print is deterministic");
}

#[test]
fn fixed_point_text_round_trips() {
    assert_eq!(dec_fixed_text(25, 3).as_deref(), Some("250000000000000000000000000"));
    assert_eq!(dec_fixed_text(-7, 0).as_deref(), Some("-70000000000000000000000000000"));
    assert_eq!(dec_fixed_text(0, 5).as_deref(), Some("0"));
    assert_eq!(dec_fixed_text(1, 29), None, "scale 29 is no Decimal128");
    for (m, s) in [(25, 3), (-7, 0), (1, 28), (9_999_999_999_999_999_999_999_999_999_999_999, 0), (-123_456_789, 4)] {
        let d = dec_from_fixed_text(&dec_fixed_text(m, s).expect("fixed")).expect("decimal");
        assert_eq!((d.mantissa(), d.scale()), (m, s));
    }
    assert_eq!(dec_from_fixed_text("1").map(|d| (d.mantissa(), d.scale())), Some((1, 28)), "one unit is 1e-28");
    assert_eq!(dec_from_fixed_text(&"9".repeat(35)), None, "35 digits are no Decimal128");
    assert_eq!(dec_from_fixed_text("x1"), None);
}

#[test]
fn inexact_decimal_conversions_fail_closed() {
    let module = check_sal(UNSUPPORTED);
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    for name in ["truncate", "fromFloat"] {
        let err = lower_fir_fn(&spec, name).expect_err("unsupported");
        assert!(matches!(&err, FirError::Unsupported { fn_name, .. } if fn_name == name), "{err}");
    }
    assert!(lower_module_to_fir(&module, None).is_err());
}
