import HighCoreActualRowIff
open scoped BigOperators
namespace Erdos287

/-- A chosen high cutoff t per row whose physical power is at
least M/D leaves at most D top sites. The remaining geometric
core size is charged separately. -/
theorem high_core_small_top_budget (P C:Finset ℕ) (h t D:ℕ→ℕ) (a M:ℕ)
    (ha:0<a) (hP:∀ p∈P,p.Prime ∧ M≤D p*p^t p) :
    (C∪P.biUnion (fun p=>(highRow (Finset.Icc a M) (fun q=>q^h q) p).filter
      (fun n=>p^t p∣n))).card≤C.card+∑ p∈P,D p := by
  classical
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro p hp
  let R:=(highRow (Finset.Icc a M) (fun q=>q^h q) p).filter (fun n=>p^t p∣n)
  have hsub:R⊆highCarrierSupport (Finset.Icc a M) {p} (fun q=>q^t q):=by
    intro n hn
    obtain ⟨hnR,hnD⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨p,by simp,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnR).1,hnD⟩⟩
  have hh:=joint_cutoff_card {p} a M (D p) t ha (fun q hq=>by
    have he:q=p:=Finset.mem_singleton.mp hq
    subst q
    exact hP p hp)
  simp at hh
  exact (Finset.card_le_card hsub).trans hh
#print axioms high_core_small_top_budget
end Erdos287
