import ProtectedWindowInterpolation
open scoped BigOperators
namespace Erdos287

/-- Fractional coefficients on the union of two consecutive windows:
every common site has coefficient one, exactly the two endpoints
may be fractional. -/
def windowCoeff (i k : ℕ) (lam : ℚ) (j : ℕ) : ℚ :=
  if j=i then lam else if j=i+k then 1-lam
  else if i < j ∧ j < i+k then 1 else 0

theorem window_coeff_bounds (i k : ℕ) (lam : ℚ) (h0 : 0≤lam) (h1 : lam≤1)
    (j : ℕ) : 0≤windowCoeff i k lam j ∧ windowCoeff i k lam j≤1 := by
  unfold windowCoeff
  split <;> try (constructor <;> linarith)
  split <;> try (constructor <;> linarith)
  split <;> constructor <;> norm_num

theorem window_coeff_binary (i k j : ℕ) (lam : ℚ) (hi : j≠i) (hj : j≠i+k) :
    windowCoeff i k lam j=0 ∨ windowCoeff i k lam j=1 := by
  simp [windowCoeff,hi,hj]
  omega

def integralWindowCoeff (i k j : ℕ) : ℚ := if i≤j ∧ j < i+k then 1 else 0

theorem window_coeff_mix (i k j : ℕ) (hk : 0<k) (lam : ℚ) :
    windowCoeff i k lam j =
    lam*integralWindowCoeff i k j+(1-lam)*integralWindowCoeff (i+1) k j := by
  unfold windowCoeff integralWindowCoeff
  by_cases he : j=i
  · subst j
    simp [show ¬ (i + 1 ≤ i) by omega,show i < i+k by omega]
  by_cases he' : j=i+k
  · subst j
    simp [he,show k≠0 by omega,show 1≤k by omega,show i + 1 ≤ i + k by omega,show i + k < i + 1 + k by omega]
  by_cases hc : i < j ∧ j < i+k
  · simp [he,he',hc,show i ≤ j by omega,show j < i + k by omega,
      show i + 1 ≤ j by omega,show j < i + 1 + k by omega] 
  · have hn : ¬ (i≤j ∧ j < i+k) := by omega
    have hn' : ¬ (i+1≤j ∧ j < i+1+k) := by omega
    simp only [if_neg he,if_neg he',if_neg hc,if_neg hn,if_neg hn',mul_zero,add_zero]

/-- Any collection of linear watched arithmetic coordinates which is
unchanged under the two windows is unchanged under their mixture. -/
theorem window_watched_mix {I : Type*} [DecidableEq I] (S : Finset ℕ)
    (w : I→ℕ→ℚ) (t : I→ℚ) (i k : ℕ) (hk : 0<k) (lam : ℚ)
    (h1 : ∀ q,∑ j∈S,w q j*integralWindowCoeff i k j=t q)
    (h2 : ∀ q,∑ j∈S,w q j*integralWindowCoeff (i+1) k j=t q) :
    ∀ q,∑ j∈S,w q j*windowCoeff i k lam j=t q := by
  intro q
  simp only [window_coeff_mix i k _ hk lam]
  simp_rw [mul_add,←mul_assoc,mul_comm (w q _) lam,mul_comm (w q _) (1-lam),mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,h1,h2]
  ring

#print axioms window_coeff_bounds
#print axioms window_coeff_binary
#print axioms window_watched_mix
end Erdos287
