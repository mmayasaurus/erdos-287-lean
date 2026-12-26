import UpperLayerActualFixture
import ContactPeriodBudget
open scoped BigOperators
namespace Erdos287

/-- The genuine proper-power fixture: process 13², then 11².
They have disjoint exact valuation rows; adjacency alone blocks
at most two sites of the second row, even if a previous row
selected more than two sites. These explicit counts illustrate
where the supply criterion may become tight. -/
theorem layers169_121_contact (F C:Finset ℕ)
    (hF:∀ n∈F,169∣n)
    (hC:∀ n∈C,0<n ∧ n≤1000 ∧ 121∣n)
    (hblock:∀ n∈C,n+1∈F ∨ n-1∈F) :
    C.card≤2 := by
  have hh:=prior_row_block_budget 121 169 1000 F C (by decide) (by decide) (by decide) hF hC hblock
  exact hh.trans (min_le_right _ _)

def layer121Pool : Finset ℕ := (Finset.Icc 1 8).image (fun c=>121*c)
def layer169Pool : Finset ℕ := (Finset.Icc 1 5).image (fun c=>169*c)

/-- Here the exact finite contact test is better than the generic
bound: neither neighboring direction occurs between the two
specific layers. -/
theorem no_contact_121_169 :
    ∀ n∈layer121Pool,∀ m∈layer169Pool,n≠m ∧ n+1≠m ∧ m+1≠n := by
  decide +kernel
#print axioms layers169_121_contact
#print axioms no_contact_121_169
end Erdos287
