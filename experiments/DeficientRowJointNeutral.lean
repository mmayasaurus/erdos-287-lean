import DeficientMatchingMass
import MatchedHighRowGrid
open scoped BigOperators
namespace Erdos287

/-- Exact mass neutrality from arbitrary many high-prime neutral
    rows and a partially adjacent (but cardinality-preserving)
    matching. Unlike the perfect-adjacency criterion this allows
    a quantified number of distant pairs. -/
theorem deficient_joint_row_neutral {I:Type*} [DecidableEq I]
    (S:Finset I) (R A C:Finset ℕ) (f:ℕ→ℕ) (a b L:ℕ)
    (p:I→ℕ) (Rc Ac:I→Finset ℕ)
    (ha:0<a) (hL:0<L)
    (hR:∀ n∈R,a≤n ∧ n≤b) (hA:∀ n∈A,a≤n ∧ n≤b)
    (himg:R.image f=A) (hinj:Set.InjOn f (↑R:Set ℕ))
    (hC:C⊆R) (hadj:∀ n∈C,adjacentSites n (f n))
    (hp:∀ i∈S,0<p i)
    (hr:∀ i∈S,∀ c∈Rc i,0<c ∧ c∣L)
    (hac:∀ i∈S,∀ c∈Ac i,0<c ∧ c∣L)
    (hdiv:∀ i∈S,(p i:ℤ)∣((∑ c∈Ac i,L/c:ℕ):ℤ)-((∑ c∈Rc i,L/c:ℕ):ℤ))
    (hassemble:(∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)=
      ∑ i∈S,((∑ c∈Ac i,(1:ℚ)/(p i*c:ℕ))-(∑ c∈Rc i,(1:ℚ)/(p i*c:ℕ))))
    (hsmall:(L:ℚ)*((C.card:ℚ)/((a:ℚ)*(a+1))+
      ((R\C).card:ℚ)*(1/(a:ℚ)-1/(b:ℚ)))<1) :
    (∑ n∈A,(1:ℚ)/n)=(∑ n∈R,(1:ℚ)/n) := by
  apply deficient_grid_neutral R A C f a b L ha hL hR hA himg hinj hC hadj _ hsmall
  rw [hassemble]
  apply sum_signed_grids
  intro i hi
  exact cofactor_row_signed_grid (Rc i) (Ac i) (p i) L (hp i hi) hL
    (hr i hi) (hac i hi) (hdiv i hi)

#print axioms deficient_joint_row_neutral
end Erdos287
