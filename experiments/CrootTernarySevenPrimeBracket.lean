import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def triSevenPrimes:Finset ℕ:={29,31,37,41,43,53,59}
def triSevenEven:Finset ℕ:=(Finset.Icc 92 592).filter (fun n=>n%2=0)
def triSevenBase:Finset ℕ:=triSevenEven∪{145,159,177,205,341,387,451,533,551,583,589}
def triSevenRemove:Finset ℕ:={256,340,352,388,452,486,512}
def triSevenAdd:Finset ℕ:={255,257,339,341,351,353,387,389,451,453,485,487,511,513}
def triSevenRepaired:Finset ℕ:=(triSevenBase\triSevenRemove)∪triSevenAdd
def triSevenBelow:Finset ℕ:=triSevenRepaired∪{103,479,575}
def triSevenAbove:Finset ℕ:=triSevenRepaired∪{131,299,391}

theorem tri_seven_geometry (S:Finset ℕ) (hS:S=triSevenBelow∨S=triSevenAbove):
    S⊆Finset.Icc 92 592∧gapSafe S 92 592 := by
  have h:∀ T:Finset ℕ,T=triSevenBelow∨T=triSevenAbove→
      T⊆Finset.Icc 92 592∧92∈T∧592∈T∧
      (∀ i:Fin 500,(i.val+92)∈T∨(i.val+93)∈T) := by
    intro T hT
    rcases hT with rfl|rfl <;> decide +kernel
  obtain ⟨hb,ha,he,hg⟩:=h S hS
  refine ⟨hb,ha,he,?_⟩
  intro i hi hj
  have hh:=hg ⟨i-92,by omega⟩
  simpa [show i-92+92=i by omega,show i-92+93=i+1 by omega] using hh

theorem tri_seven_digits (S:Finset ℕ) (hS:S=triSevenBelow∨S=triSevenAbove):
    (Nat.lcmUpto 592/Nat.lcmUpto 512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (243∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (∀ p∈triSevenPrimes,p∣∑ n∈S,Nat.lcmUpto 592/n) := by
  rcases hS with rfl|rfl <;> decide +kernel

theorem tri_seven_bracket:
    crootMass triSevenBelow<1∧1<crootMass triSevenAbove∧
    1-crootMass triSevenBelow<1/10000000∧crootMass triSevenAbove-1<1/10000000 ∧
    triSevenBelow.card=269∧triSevenAbove.card=269 := by decide +kernel

#print axioms tri_seven_geometry
#print axioms tri_seven_digits
#print axioms tri_seven_bracket
end
end Erdos287
