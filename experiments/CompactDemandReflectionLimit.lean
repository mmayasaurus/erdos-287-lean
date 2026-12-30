import CompactDemandReflection
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem reflected_rank_card_limit {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ) (hm:0<m)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x)
    (hc:demandCentre R D w%m≠0):
    (shiftedDemandResidues R D w m).card≤m-2 := by
  let c:=demandCentre R D w%m
  have hsub:shiftedDemandResidues R D w m⊆((Finset.range m).erase 0).erase c:=by
    intro r hr
    refine Finset.mem_erase.mpr ⟨fun he=>demand_reflected_zero_absent R D w m hm hD hbad ((show r=demandCentre R D w%m from he) ▸ hr),?_⟩
    refine Finset.mem_erase.mpr ⟨fun he=>demand_zero_absent R D w m hD hbad (he ▸ hr),?_⟩
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hcMem:c∈(Finset.range m).erase 0 :=
    Finset.mem_erase.mpr ⟨hc,Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩
  have hzero:0∈Finset.range m:=Finset.mem_range.mpr hm
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hcMem,Finset.card_erase_of_mem hzero,Finset.card_range] at hh
  omega

def reflectedFixtureR : Finset ℕ := {9,10,8,11,2,5}
def reflectedFixtureD : Finset ℕ := {10,11,2}
theorem reflected_fixture_tight :
    shiftedDemandResidues reflectedFixtureR reflectedFixtureD id 13={1,2,5,6,10,11} ∧
    ((reflectedFixtureD.image (fun d=>d%13))∪
      (reflectedFixtureD.image (fun d=>demandReflect 13 (demandCentre reflectedFixtureR reflectedFixtureD id) (d%13))))=
      shiftedDemandResidues reflectedFixtureR reflectedFixtureD id 13 := by decide +kernel

theorem rank_ten_reflected_size :
    (shiftedDemandResidues rankTenRow rankTenDemand rankTenWeight 17).card=15 ∧
    demandCentre rankTenRow rankTenDemand rankTenWeight%17=10 := by decide +kernel

#print axioms reflected_rank_card_limit
#print axioms reflected_fixture_tight
#print axioms rank_ten_reflected_size
end Erdos287
