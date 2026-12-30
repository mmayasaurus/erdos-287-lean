import CompactDemandRankBound
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shiftedDemandResidues {α:Type*} [DecidableEq α] (R D:Finset α) (w:α→ℕ) (m:ℕ):Finset ℕ :=
  (R\D).powerset.image (fun T => ((∑ x∈D,w x)+(∑ x∈T,w x))%m)

theorem demand_zero_absent {α:Type*} [DecidableEq α] (R D:Finset α) (w:α→ℕ) (m:ℕ)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x):
    0∉shiftedDemandResidues R D w m := by
  intro h
  obtain ⟨T,hT,he⟩:=Finset.mem_image.mp h
  exact hbad ((demand_completion_iff R D w m hD).mpr
    ⟨T,Finset.mem_powerset.mp hT,Nat.dvd_of_mod_eq_zero he⟩)

theorem demand_single_residue_mem {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x):
    ∀ d∈D,w d%m∈shiftedDemandResidues R D w m := by
  classical
  intro d hd
  obtain ⟨S,hS,hDS,hs⟩:=hmin d hd
  have hn:d∉S:=by
    intro hmem
    apply hbad
    refine ⟨S,hS,?_,hs⟩
    intro x hx
    by_cases he:x=d
    · exact he ▸ hmem
    · exact hDS (Finset.mem_erase.mpr ⟨he,hx⟩)
  have hdis:Disjoint (D.erase d) (S\D):=Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_of_mem_erase hx))
  have he:D.erase d∪(S\D)=S:=by
    ext x
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff]
    constructor
    · rintro (h|h);exact hDS (Finset.mem_erase.mpr h);exact h.1
    · intro hx
      by_cases h:x∈D
      · exact Or.inl ⟨fun he=>hn (he ▸ hx),h⟩
      · exact Or.inr ⟨hx,h⟩
  have hc:m∣(∑ x∈D.erase d,w x)+(∑ x∈S\D,w x):=by rw [←Finset.sum_union hdis,he];exact hs
  refine Finset.mem_image.mpr ⟨S\D,Finset.mem_powerset.mpr ?_,?_⟩
  · intro x hx
    obtain ⟨hxS,hxD⟩:=Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hS hxS,hxD⟩
  · have hh:((∑ x∈D.erase d,w x)+(∑ x∈S\D,w x))%m=0:=Nat.mod_eq_zero_of_dvd hc
    have hDsum: (∑ x∈D.erase d,w x)+w d=∑ x∈D,w x:=Finset.sum_erase_add D w hd
    rw [←hDsum]
    rw [show (∑ x∈D.erase d,w x)+w d+(∑ x∈S\D,w x)=(∑ x∈D.erase d,w x)+(∑ x∈S\D,w x)+w d by ring]
    rw [Nat.add_mod,hh,Nat.zero_add,Nat.mod_mod]

theorem demand_residue_rank_bound {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x):
    (D.image (fun d=>w d%m)).card≤(shiftedDemandResidues R D w m).card := by
  apply Finset.card_le_card
  intro r hr
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hr
  exact demand_single_residue_mem R D w m hD hbad hmin d hd

theorem demand_residue_card_limit {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ) (hm:0<m)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x):
    (shiftedDemandResidues R D w m).card≤m-1 := by
  have hsub:shiftedDemandResidues R D w m⊆(Finset.range m).erase 0:=by
    intro r hr
    refine Finset.mem_erase.mpr ⟨fun he=>demand_zero_absent R D w m hD hbad (he ▸ hr),?_⟩
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hh:=Finset.card_le_card hsub
  simpa [Finset.card_erase_of_mem (Finset.mem_range.mpr hm)] using hh

#print axioms demand_residue_rank_bound
#print axioms demand_residue_card_limit
end Erdos287
