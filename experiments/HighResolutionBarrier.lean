import HighDensityExactConditional
open scoped BigOperators
namespace Erdos287

/-- The particular error bound 4M/(Qa)+1/a cannot reach the
complementary LCM quantum at the Rosa-scale cutoff X≥sqrt(M),
even before considering the dependence of Q on the threshold.
For X≥8, LCM(X)≥2^X≥X²≥M≥a. -/
theorem high_resolution_barrier (M X a Q:ℕ) (hX:8≤X) (ha:0<a) (hQ:0<Q)
    (haM:a≤M) (hM:M≤X*X) :
    (1:ℚ)/Nat.lcmUpto X≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  have hsq : ∀ x:ℕ,8≤x→x*x≤2^x := by
    intro x hx
    induction x with
    | zero=>omega
    | succ x ih=>
      by_cases h:x<8
      · have he:x=7:=by omega
        subst x
        decide
      · have hs:=ih (by omega)
        rw [pow_succ]
        have hh: (x+1)*(x+1)≤2*(x*x) := by nlinarith
        omega
  have hC : M≤Nat.lcmUpto X := hM.trans ((hsq X hX).trans (Chebyshev.two_pow_le_lcmUpto (by omega)))
  have haC:(a:ℚ)≤Nat.lcmUpto X:=by exact_mod_cast haM.trans hC
  have ha':(0:ℚ)<a:=by exact_mod_cast ha
  have hQ':(0:ℚ)<Q:=by exact_mod_cast hQ
  have hC':(0:ℚ)<Nat.lcmUpto X:=by exact_mod_cast Nat.lcmUpto_pos X
  calc
    _ ≤ 1/(a:ℚ) := one_div_le_one_div_of_le ha' haC
    _ ≤ _ := by
      push_cast
      apply (div_le_div_iff₀ ha' (by positivity)).2
      nlinarith
#print axioms high_resolution_barrier
end Erdos287
