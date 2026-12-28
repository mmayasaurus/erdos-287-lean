import MediumRowContactCharge
import CompactProtectedGeometry
open scoped BigOperators
namespace Erdos287
/-- In a nearly full gap-safe set, a fixed even reserve loses at
most three sites per hole (the site and its two neighbors),
plus the two endpoints. -/
def safeEvenReserve (P A:Finset ℕ) (a M:ℕ):Finset ℕ:=
  P.filter (fun d=>a<d∧d<M∧d∈A∧d-1∈A∧d+1∈A)
theorem sparse_safe_reserve_count (P A:Finset ℕ) (a M:ℕ)
    (ha:0<a) (hP:P⊆Finset.Icc a M)(hA:A⊆Finset.Icc a M)
    (hg:compactGapSafe A a M):
    P.card≤(safeEvenReserve P A a M).card+3*(Finset.Icc a M\A).card+2 := by
  classical
  let H:=Finset.Icc a M\A
  let S:=safeEvenReserve P A a M
  let F:=P.filter (fun d=>d-1∈H∨d+1∈H)
  have hF:F.card≤2*H.card:=blocked_sites_card P H (fun d hd=>ha.trans_le (Finset.mem_Icc.mp (hP hd)).1)
  have hsub:P⊆S∪(H∪(F∪{a,M})):=by
    intro d hd
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp (hP hd)
    by_cases hda:d=a
    · simp [hda]
    by_cases hdM:d=M
    · simp [hdM]
    by_cases hA':d∈A
    · by_cases h1:d-1∈A
      · by_cases h2:d+1∈A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd,by omega,by omega,hA',h1,h2⟩)
        · have hh:d+1∈H:=Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd,Or.inr hh⟩)))
      · have hh:d-1∈H:=Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd,Or.inl hh⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hP hd,hA'⟩))
  have he:({a,M}:Finset ℕ).card≤2:=by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hc:=Finset.card_le_card hsub
  have hc1:=Finset.card_union_le S (H∪(F∪{a,M}))
  have hc2:=Finset.card_union_le H (F∪{a,M})
  have hc3:=Finset.card_union_le F ({a,M}:Finset ℕ)
  change P.card≤S.card+3*H.card+2
  omega
#print axioms sparse_safe_reserve_count
end Erdos287
