import CompactDemandToggleCube
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def toggleR : Finset ℕ:=Finset.Icc 1 16
def toggleD : Finset ℕ:={1,2,3,6,7,8,10,13,16}
def toggleF : Finset ℕ:={4,14}
def toggleT (d:ℕ):Finset ℕ:=
  if d=1 then {4,15} else if d=2 then {4,5,11,12,14,15} else
  if d=3 then {5,9,12,14} else if d=6 then {5,11,14,15} else
  if d=7 then {14} else if d=8 then {9,11,12} else
  if d=10 then {5,11,14} else if d=13 then {5,9,11} else
  if d=16 then {4,5} else ∅
def toggleW (i:ℕ):ℕ:=shortInverse 257 i
def toggleCube : Finset ℕ:=demandCubeResidues toggleD toggleF toggleW 257 toggleT
def toggleReflected : Finset ℕ:=toggleCube∪toggleCube.image (demandReflect 257 (demandCentre toggleR toggleD toggleW))

theorem toggle_fixture_witnesses :
    (∀ d∈toggleD,toggleT d⊆toggleR\toggleD) ∧
    (∀ d∈toggleD,((∑ x∈toggleD,toggleW x)+(∑ x∈toggleT d,toggleW x))%257=toggleW d%257) := by
  decide +kernel

theorem toggle_fixture_card : toggleReflected.card=72 := by decide +kernel

theorem toggle_fixture_rank : 72≤(shiftedDemandResidues toggleR toggleD toggleW 257).card := by
  have h:=demand_cube_reflect_rank toggleR toggleD toggleF toggleW 257 toggleT (by decide)
    (by decide +kernel) toggle_fixture_witnesses.1 (by decide +kernel)
  change toggleReflected.card≤_ at h
  rw [toggle_fixture_card] at h
  exact h

theorem toggle_fixture_impossible :
    0∉shiftedDemandResidues toggleR toggleD toggleW 257 := by decide +kernel

#print axioms toggle_fixture_witnesses
#print axioms toggle_fixture_card
#print axioms toggle_fixture_rank
#print axioms toggle_fixture_impossible
end Erdos287
