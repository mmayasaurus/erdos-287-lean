import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def dySevenPrimes:Finset ℕ:={29,31,37,41,43,53,59}
def dySevenEven:Finset ℕ:=(Finset.Icc 92 592).filter (fun n=>n%2=0)
def dySevenBase:Finset ℕ:=dySevenEven∪{145,159,177,205,341,387,451,533,551,583,589}
def dySevenRemove:Finset ℕ:={160,176,256,512,552,584}
def dySevenAdd:Finset ℕ:={159,161,175,177,255,257,511,513,551,553,583,585}
def dySevenRepaired:Finset ℕ:=(dySevenBase\dySevenRemove)∪dySevenAdd
def dySevenBelow:Finset ℕ:=dySevenRepaired∪{107,149,419}
def dySevenAbove:Finset ℕ:=dySevenRepaired∪{95,179,429}

theorem dy_seven_geometry (S:Finset ℕ) (hS:S=dySevenBelow∨S=dySevenAbove):
    S⊆Finset.Icc 92 592∧gapSafe S 92 592 := by
  have h:∀ T:Finset ℕ,T=dySevenBelow∨T=dySevenAbove→
      T⊆Finset.Icc 92 592∧92∈T∧592∈T∧
      (∀ i:Fin 500,(i.val+92)∈T∨(i.val+93)∈T) := by
    intro T hT
    rcases hT with rfl|rfl <;> decide +kernel
  obtain ⟨hb,ha,he,hg⟩:=h S hS
  refine ⟨hb,ha,he,?_⟩
  intro i hi hj
  have hh:=hg ⟨i-92,by omega⟩
  simpa [show i-92+92=i by omega,show i-92+93=i+1 by omega] using hh

theorem dy_seven_digits (S:Finset ℕ) (hS:S=dySevenBelow∨S=dySevenAbove):
    (Nat.lcmUpto 592/Nat.lcmUpto 512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (∀ p∈dySevenPrimes,p∣∑ n∈S,Nat.lcmUpto 592/n) := by
  rcases hS with rfl|rfl <;> decide +kernel

theorem dy_seven_bracket:
    crootMass dySevenBelow<1∧1<crootMass dySevenAbove∧
    1-crootMass dySevenBelow<1/10000000∧crootMass dySevenAbove-1<1/10000000 ∧
    dySevenBelow.card=267∧dySevenAbove.card=267 := by decide +kernel

#print axioms dy_seven_geometry
#print axioms dy_seven_digits
#print axioms dy_seven_bracket
end
end Erdos287
