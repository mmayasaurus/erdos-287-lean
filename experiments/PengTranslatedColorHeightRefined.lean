import PengTranslatedColorCount
open scoped BigOperators
namespace Erdos287
/-- Combine the independence constraint and interval spacing.
The higher valuation classes have geometrically decreasing
capacity, even for an enormous simultaneous translation. -/
theorem peng_sparse_translated_refined_count (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r:ℕ) (hu:0<u) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤∑ c∈Finset.range (Nat.log 2 (u+H)+1),min r (H/2^(c+1)+1) := by
  apply peng_sparse_color_variable_budget A E u H _
    hu hmax hdiv hsym
  intro c hc S hS hcol hind
  apply le_min (hcap S hS hind)
  have hs:S⊆A.filter (fun a=>(u+a).factorization 2=c):=
    fun a ha=>Finset.mem_filter.mpr ⟨hS ha,hcol a ha⟩
  exact (Finset.card_le_card hs).trans (peng_translated_color_count A u H c hu hmax)
#print axioms peng_sparse_translated_refined_count
end Erdos287
