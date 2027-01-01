import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fiveSevenPrimes:Finset ℕ:={29,31,37,41,43,53,59}
def fiveSevenEven:Finset ℕ:=(Finset.Icc 96 592).filter (fun n=>n%2=0)
def fiveSevenBase:Finset ℕ:=fiveSevenEven∪{145,159,177,205,341,387,451,533,551,583,589}
def fiveSevenRemove:Finset ℕ:={250,500,144,176,256,340,352,452,504,512,552,486}
def fiveSevenAdd:Finset ℕ:={143,145,175,177,249,251,255,257,339,341,351,353,451,453,485,487,499,501,503,505,511,513,551,553,565,575}
def fiveSevenRepaired:Finset ℕ:=(fiveSevenBase\fiveSevenRemove)∪fiveSevenAdd
def fiveSevenBelow:Finset ℕ:=fiveSevenRepaired∪{121,137,233,277}
def fiveSevenAbove:Finset ℕ:=fiveSevenRepaired∪{109,121,269,433}

theorem five_seven_geometry (S:Finset ℕ) (hS:S=fiveSevenBelow∨S=fiveSevenAbove):
    S⊆Finset.Icc 96 592∧gapSafe S 96 592 := by
  have h:∀ T:Finset ℕ,T=fiveSevenBelow∨T=fiveSevenAbove→
      T⊆Finset.Icc 96 592∧96∈T∧592∈T∧
      (∀ i:Fin 496,(i.val+96)∈T∨(i.val+97)∈T) := by
    intro T hT
    rcases hT with rfl|rfl <;> decide +kernel
  obtain ⟨hb,ha,he,hg⟩:=h S hS
  refine ⟨hb,ha,he,?_⟩
  intro i hi hj
  have hh:=hg ⟨i-96,by omega⟩
  simpa [show i-96+96=i by omega,show i-96+97=i+1 by omega] using hh

theorem five_seven_digits (S:Finset ℕ) (hS:S=fiveSevenBelow∨S=fiveSevenAbove):
    (Nat.lcmUpto 592/Nat.lcmUpto 512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (243∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (125∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (∀ p∈fiveSevenPrimes,p∣∑ n∈S,Nat.lcmUpto 592/n) := by
  rcases hS with rfl|rfl <;> decide +kernel

theorem five_seven_bracket:
    crootMass fiveSevenBelow<1∧1<crootMass fiveSevenAbove∧
    1-crootMass fiveSevenBelow<1/10000000∧crootMass fiveSevenAbove-1<1/10000000 ∧
    fiveSevenBelow.card=273∧fiveSevenAbove.card=273 := by decide +kernel

#print axioms five_seven_geometry
#print axioms five_seven_digits
#print axioms five_seven_bracket
end
end Erdos287
