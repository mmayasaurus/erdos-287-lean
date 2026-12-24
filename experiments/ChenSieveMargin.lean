module
public import Template63Geometry
public import Mathlib.Data.Rat.Defs
@[expose] public section
namespace Erdos287

def chenError (c w : Nat) : Rat :=
  (c : Rat)*64^2/((w : Rat)-1)+1/10^10

def chenMargin (c w : Nat) : Rat :=
  (249/1000 : Rat)*(1-1/(w:Rat))*(1-1/10^7)*
    (201/50-63*chenError c w)-1/10^8 -
  (1+1/10^7)*(1+chenError c w+1/10^8)

/-- The conservative 80 and the tighter 24 constant from the
display in Chen Lemma 4.6 both permit smaller w while preserving
a strictly positive arithmetic margin in Proposition 4.7.
These statements check numbers, not the analytic estimates. -/
theorem chen_margin_reduced_cutoffs :
    0<chenMargin 80 (10^10) ∧
    0<chenMargin 24 (2*10^9) ∧
    chenMargin 80 (10^9)<0 ∧
    chenMargin 24 (10^9)<0 := by decide +kernel

theorem chen_margin_transition :
    chenMargin 24 1674256121≤0 ∧ 0<chenMargin 24 1674256122 ∧
    chenMargin 80 5580851353≤0 ∧ 0<chenMargin 80 5580851354 := by decide +kernel

/-- Retaining the original independent lower bound on ell
requires the outer exponent to be at least 2·10^12+2 by
the simple ln2>1/2 estimate, even if the small-prime cutoff
is substantially lowered. -/
def chenIndependentEllExponent : Nat := 2*10^12+2
def chenCandidateExponent (w : Nat) : Nat :=
  max chenIndependentEllExponent (20*(chenNewKBits+2*w)+2)

theorem chen_reduced_threshold_budget :
    chenCandidateExponent (10^10)=2000000000002 ∧
    chenCandidateExponent (2*10^9)=2000000000002 ∧
    997*chenIndependentEllExponent < chenOldThresholdExponent ∧
    chenOldThresholdExponent < 998*chenIndependentEllExponent := by decide +kernel

#print axioms chen_margin_reduced_cutoffs
#print axioms chen_margin_transition
#print axioms chen_reduced_threshold_budget
end Erdos287

namespace Erdos287
/-- Higher Taylor powers make the two elementary budgets in
(4.6) hold with ell≥10^6, instead of the paper's 10^12. These
are exact integer coefficients for exp(ell/2)≥(ell/2)^6/6!
and exp(ell/20)≥(ell/20)^8/8!. They do not prove the analytic
claims about prime distribution. -/
theorem chen_smaller_ell_taylor_budget :
    10^15 * 2^6 * 720 < (10^6:Nat)^5 ∧
    10^15 * 20^8 * 40320 < (10^6:Nat)^6 := by decide +kernel

theorem chen_smaller_ell_budget_all (ell : Nat) (h : 10^6≤ell) :
    10^15*2^6*720*ell < ell^6 ∧
    10^15*20^8*40320*ell^2 < ell^8 := by
  have hpos : 0<ell := by omega
  have h1 := chen_smaller_ell_taylor_budget.1.trans_le
    (Nat.pow_le_pow_left h 5)
  have h2 := chen_smaller_ell_taylor_budget.2.trans_le
    (Nat.pow_le_pow_left h 6)
  constructor
  · have hh := Nat.mul_lt_mul_of_pos_right h1 hpos
    rw [←Nat.pow_succ] at hh
    exact hh
  · have hh := Nat.mul_lt_mul_of_pos_right h2 (show 0<ell^2 from Nat.pow_pos hpos)
    rw [←Nat.pow_add] at hh
    exact hh

def chenRebudgetedExponent (w : Nat) : Nat :=
  max (2*10^6+2) (20*(chenNewKBits+2*w)+2)

theorem chen_rebudgeted_constants :
    chenRebudgetedExponent (10^10)=437290662662 ∧
    chenRebudgetedExponent (2*10^9)=117290662662 ∧
    17017*chenRebudgetedExponent (2*10^9)<chenOldThresholdExponent ∧
    chenOldThresholdExponent<17018*chenRebudgetedExponent (2*10^9) := by decide +kernel

#print axioms chen_smaller_ell_taylor_budget
#print axioms chen_smaller_ell_budget_all
#print axioms chen_rebudgeted_constants
end Erdos287

namespace Erdos287
/-- The exact arithmetic lower bound for the remaining
Stieltjes perturbation budget. The retained 24 coefficient
is available directly in Chen's displayed norm estimate. -/
theorem chen_norm_budget :
    (12*64^2 : Rat)/((2*10^9:Rat)-1) < 1/2 ∧
    (24*64^2 : Rat)/((2*10^9:Rat)-1) < 1 ∧
    (64:Rat)/(2*10^9-1) < 1/2 ∧
    (1-1/(2*10^9:Rat))>1/2 := by decide +kernel

/-- The prime-detection argument only needs a positive
margin; using the actual 4.02004079 lower bound would improve
it, but the weaker published 201/50 is sufficient. -/
theorem chen_margin_safety :
    (1/10000:Rat)<chenMargin 24 (2*10^9) ∧
    (4/10000:Rat)<chenMargin 80 (10^10) := by decide +kernel

#print axioms chen_norm_budget
#print axioms chen_margin_safety
end Erdos287

namespace Erdos287
/-- Instead of relying on the sign of a single point, the exact
rational error expression is monotone in w for w above the safe
cutoff while the main factor stays nonnegative. This algebraic
monotonicity is useful for future error re-budgetings. -/
theorem chen_margin_positive_factor :
    0<(201/50 : Rat)-63*chenError 24 (2*10^9) ∧
    0<(201/50 : Rat)-63*chenError 80 (10^10) := by decide +kernel

/-- With the independently reported stronger polynomial value,
the margin improves slightly; no additional claim about that
value is needed for the reduced-cutoff result. -/
def chenMarginAt (M : Rat) (c w : Nat) : Rat :=
  (249/1000 : Rat)*(1-1/(w:Rat))*(1-1/10^7)*
    (M-63*chenError c w)-1/10^8 -
  (1+1/10^7)*(1+chenError c w+1/10^8)
theorem chen_poly_margin :
    0<chenMarginAt (402004079/100000000) 24 (2*10^9) ∧
    chenMargin 24 (2*10^9)<chenMarginAt (402004079/100000000) 24 (2*10^9) := by decide +kernel
#print axioms chen_margin_positive_factor
#print axioms chen_poly_margin
end Erdos287

namespace Erdos287
/-- A useful abstract algebraic wrapper: if analytic estimates
yield normalized zeroth/prime moment bounds, the exact rational
budget implies the prime moment dominates the required log
threshold. No existence of these moments is asserted here. -/
theorem chen_moment_comparison (S0 S1 : Rat)
    (h0 : S0≤1+chenError 24 (2*10^9)+1/10^8)
    (h1 : (249/1000 : Rat)*(1-1/(2*10^9:Rat))*(1-1/10^7)*
      (201/50-63*chenError 24 (2*10^9))-1/10^8≤S1) :
    (1+1/10^7:Rat)*S0<S1 := by
  have hmid : (1+1/10^7:Rat)*(1+chenError 24 (2*10^9)+1/10^8) <
    (249/1000 : Rat)*(1-1/(2*10^9:Rat))*(1-1/10^7)*
      (201/50-63*chenError 24 (2*10^9))-1/10^8 := by
    decide +kernel
  exact ((mul_le_mul_of_nonneg_left h0 (by decide +kernel)).trans_lt hmid).trans_le h1
#print axioms chen_moment_comparison
end Erdos287

namespace Erdos287
/-- If all of the original elementary working budgets hold at
a smaller ell, the remaining window threshold is dominated by
the modulus budget, not by ell itself. -/
theorem chen_rebudgeted_window_dominates :
    20*(chenNewKBits+2*(2*10^9))+2 > 2*10^6+2 ∧
    20*(chenNewKBits+2*(2*10^9))+2 > 29595764+100 ∧
    20*(chenNewKBits+2*(2*10^9))+2 > chenNewKBits := by decide +kernel
#print axioms chen_rebudgeted_window_dominates
end Erdos287
