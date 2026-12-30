import CompactMultiLevelPole
import CompactRatDenClear
open scoped BigOperators
namespace Erdos287.CompactPole
open Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def tieThreeS : Finset ℕ:={18,19,20,21,22,23,24,25,26,28,29,31,32,33,34,35,36}
def tieFourS : Finset ℕ:={44,46,48,49,51,53,55,57,59,60,61,62,63,65,67,69,70,72,73,75,77,78,80,82,83,84,86,88,90,92,93}
def tieTripleS : Finset ℕ:={107,108,110,111,112,114,116,117,118,120,122,123,125,127,129,131,132,134,135,136,138,139,140,142,143,145,147,148,150,151,153,154,156,157}
def physicalRow (S : Finset ℕ) (p e : ℕ):Finset ℕ:=S.filter (fun n=>n.factorization p=e)

theorem tie_three_fixture :
    (∀ n∈Finset.Ico 18 36,n∈tieThreeS∨n+1∈tieThreeS) ∧
    (gridMass (physicalRow tieThreeS 3 2)).den.factorization 3=1 ∧
    (gridMass (physicalRow tieThreeS 3 1)).den.factorization 3=1 ∧
    ¬3∣(gridMass tieThreeS).den ∧ gridMass tieThreeS≠1 := by
  decide +kernel

theorem tie_four_fixture :
    (∀ n∈Finset.Ico 44 93,n∈tieFourS∨n+1∈tieFourS) ∧
    (∀ e∈Finset.Icc 1 4,(gridMass (physicalRow tieFourS 2 e)).den.factorization 2=1) ∧
    ¬2∣(gridMass tieFourS).den ∧ gridMass tieFourS≠1 := by
  decide +kernel

theorem tie_triple_fixture :
    (∀ n∈Finset.Ico 107 157,n∈tieTripleS∨n+1∈tieTripleS) ∧
    (∀ e∈Finset.Icc 1 3,(gridMass (physicalRow tieTripleS 3 e)).den.factorization 3=1) ∧
    ¬3∣(gridMass tieTripleS).den ∧ gridMass tieTripleS≠1 := by
  decide +kernel
#print axioms tie_three_fixture
#print axioms tie_four_fixture
#print axioms tie_triple_fixture
end Erdos287.CompactPole
