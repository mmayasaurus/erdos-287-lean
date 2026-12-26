import MatchedHighRowGrid
open scoped BigOperators
namespace Erdos287

/-- Exact neutrality of a matched coupled move, once each row has
    a neutral signed cofactor numerator and the row sums assemble
    into the actual removed/added denominator mass. -/
theorem matched_joint_row_neutral {I : Type*} [DecidableEq I]
    (S : Finset I) (R A : Finset ℕ) (f : ℕ→ℕ) (a L : ℕ)
    (p : I→ℕ) (Rc Ac : I→Finset ℕ)
    (ha:0<a) (hL:0<L)
    (hR:∀ n∈R,a≤n) (hA:∀ n∈A,a≤n)
    (himg:R.image f=A) (hinj:Set.InjOn f (↑R:Set ℕ))
    (hadj:∀ n∈R,adjacentSites n (f n))
    (hp:∀ i∈S,0<p i)
    (hr:∀ i∈S,∀ c∈Rc i,0<c ∧ c∣L)
    (hac:∀ i∈S,∀ c∈Ac i,0<c ∧ c∣L)
    (hdiv:∀ i∈S,(p i:ℤ)∣((∑ c∈Ac i,L/c:ℕ):ℤ)-((∑ c∈Rc i,L/c:ℕ):ℤ))
    (hassemble:(∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)=
      ∑ i∈S,((∑ c∈Ac i,(1:ℚ)/(p i*c:ℕ))-(∑ c∈Rc i,(1:ℚ)/(p i*c:ℕ))))
    (hsmall:R.card*L<a*(a+1)) :
    (∑ n∈A,(1:ℚ)/n)=(∑ n∈R,(1:ℚ)/n) := by
  apply matched_grid_neutral R A f a L ha hL hR hA himg hinj hadj _ hsmall
  rw [hassemble]
  apply sum_signed_grids
  intro i hi
  exact cofactor_row_signed_grid (Rc i) (Ac i) (p i) L (hp i hi) hL
    (hr i hi) (hac i hi) (hdiv i hi)

#print axioms matched_joint_row_neutral
end Erdos287
