module
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos287
/-- Chebyshev recurrence specialized to a real argument. -/
noncomputable def cosPoly : Nat→ℝ→ℝ
  | 0,_=>1
  | 1,y=>y
  | n+2,y=>2*y*cosPoly (n+1) y-cosPoly n y

theorem cosPoly_eq_cos (n : Nat) (x : ℝ) :
    cosPoly n (Real.cos x)=Real.cos ((n:ℝ)*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cosPoly]
  | one => simp [cosPoly]
  | more n hn hn1 =>
    rw [cosPoly,hn1,hn]
    push_cast
    have h:=Real.two_mul_cos_mul_cos x (((n:ℝ)+1)*x)
    have hminus : x-((n:ℝ)+1)*x= -((n:ℝ)*x) := by ring
    have hplus : x+((n:ℝ)+1)*x=((n:ℝ)+2)*x := by ring
    rw [hminus,hplus,Real.cos_neg] at h
    linarith
#print axioms cosPoly_eq_cos
end Erdos287
