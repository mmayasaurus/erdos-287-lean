import JointSparseMassLoss
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
open scoped BigOperators
namespace Erdos287

/-- Sieve error: if each intersection count differs by at most one
from its ideal independent density, the full exclusion error is at
most two to the number of tested conditions. The finite ambient
type can be a cofactor progression of any length. -/
theorem joint_sieve_error {α:Type*} [Fintype α] [DecidableEq α]
    (P:Finset ℕ) (S:ℕ→Finset α) (d:ℕ→ℚ)
    (X:ℚ)
    (herr:∀ T∈P.powerset,
      |((T.inf S).card:ℚ)-X*∏ p∈T,d p|≤1) :
    |((P.inf fun p=>(S p)ᶜ).card:ℚ)-X*∏ p∈P,(1-d p)|≤(2:ℚ)^P.card := by
  classical
  have hcount:=Finset.inclusion_exclusion_card_inf_compl P S
  have hcount':((P.inf fun p=>(S p)ᶜ).card:ℚ)=∑ T∈P.powerset,(-1:ℚ)^T.card*((T.inf S).card:ℚ):=by exact_mod_cast hcount
  have hprod:(∏ p∈P,(1-d p))=∑ T∈P.powerset,(-1:ℚ)^T.card*∏ p∈T,d p:=by
    simpa using Finset.prod_sub (fun _ : ℕ=>(1:ℚ)) d P
  rw [hcount',hprod,Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    |∑ T∈P.powerset,((-1:ℚ)^T.card*((T.inf S).card:ℚ)-X*((-1:ℚ)^T.card*∏ p∈T,d p))|
      ≤∑ T∈P.powerset,|(-1:ℚ)^T.card*((T.inf S).card:ℚ)-X*((-1:ℚ)^T.card*∏ p∈T,d p)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ T∈P.powerset,(1:ℚ) := by
      apply Finset.sum_le_sum
      intro T hT
      rw [show (-1:ℚ)^T.card*((T.inf S).card:ℚ)-X*((-1:ℚ)^T.card*∏ p∈T,d p)=
        (-1:ℚ)^T.card*(((T.inf S).card:ℚ)-X*∏ p∈T,d p) by ring,abs_mul,abs_pow]
      simpa using herr T hT
    _=(2:ℚ)^P.card := by simp [Finset.card_powerset]
#print axioms joint_sieve_error
end Erdos287
