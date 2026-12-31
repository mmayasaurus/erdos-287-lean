import CompactDemandGridNarrow
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def grid331R:Finset ℕ:=Finset.Icc 1 18
def grid331D:Finset ℕ:={1,8,9,10,11,13,15,18}
def grid331F:Finset ℕ:={2,3,4,6,12}
def grid331T (d:ℕ):Finset ℕ:=
  if d=1 then {7,14} else if d=8 then {2,3,4,7,12} else
  if d=9 then {2,3,4,7,12,16,17} else if d=10 then {3,7,12,14,16} else
  if d=11 then {2,4,6,7,12,17} else if d=13 then {2,5,6,7,12,16} else
  if d=15 then {7,14,16,17} else if d=18 then {3,6,12} else ∅
def grid331W (i:ℕ):ℕ:=shortInverse 331 i
def grid331Cube:Finset ℕ:=demandCubeResidues grid331D grid331F grid331W 331 grid331T
def grid331Reflected:Finset ℕ:=grid331Cube∪grid331Cube.image (demandReflect 331 (demandCentre grid331R grid331D grid331W))

theorem grid331_witnesses :
    (∀ d∈grid331D,grid331T d⊆grid331R\grid331D) ∧
    (∀ d∈grid331D,((∑ x∈grid331D,grid331W x)+(∑ x∈grid331T d,grid331W x))%331=grid331W d%331) := by
  decide +kernel

theorem grid331_reflected_card : grid331Reflected.card=210 := by decide +kernel

theorem grid331_rank : 210≤(shiftedDemandResidues grid331R grid331D grid331W 331).card := by
  have h:=demand_cube_reflect_rank grid331R grid331D grid331F grid331W 331 grid331T (by decide)
    (by decide +kernel) grid331_witnesses.1 (by decide +kernel)
  change grid331Reflected.card≤_ at h
  rw [grid331_reflected_card] at h
  exact h

theorem grid331_impossible : 0∉shiftedDemandResidues grid331R grid331D grid331W 331 := by decide +kernel

theorem grid331_numerator_card : gridSubsetNumerators 12 grid331F=Finset.Icc 0 16 := by decide +kernel

#print axioms grid331_witnesses
#print axioms grid331_reflected_card
#print axioms grid331_rank
#print axioms grid331_impossible
#print axioms grid331_numerator_card
end Erdos287
