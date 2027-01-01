import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def interiorPrimes:Finset ℕ:={29,31,37,41,43,53,59}
def interiorCore:Finset ℕ:=(Finset.Icc 88 592).filter (fun n=>n%2=0)
def interiorSeeds:Finset ℕ:=interiorCore∪{145,551,341,589,205,451,533,387,159,583,177}
def interiorBelow:Finset ℕ:=insert 553 interiorSeeds
def interiorAbove:Finset ℕ:=insert 549 interiorSeeds

theorem interior_geometry (S:Finset ℕ) (hS:S=interiorBelow∨S=interiorAbove):
    S⊆Finset.Icc 88 592∧gapSafe S 88 592 := by
  have h:∀ S:Finset ℕ,S=interiorBelow∨S=interiorAbove→
      S⊆Finset.Icc 88 592 ∧ interiorCore⊆S := by
    intro T hT
    rcases hT with rfl|rfl <;> decide +kernel
  obtain ⟨hb,hcore⟩:=h S hS
  refine ⟨hb,hcore (by decide +kernel),hcore (by decide +kernel),?_⟩
  intro i hi hj
  by_cases he:i%2=0
  · exact Or.inl (hcore (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,by omega⟩,he⟩))
  · exact Or.inr (hcore (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))

theorem interior_digits (S:Finset ℕ) (hS:S=interiorBelow∨S=interiorAbove):
    (Nat.lcmUpto 592/Nat.lcmUpto 512∣∑ n∈S,Nat.lcmUpto 592/n) ∧
    (∀ p∈interiorPrimes,p∣∑ n∈S,Nat.lcmUpto 592/n) := by
  rcases hS with rfl|rfl <;> decide +kernel

theorem interior_bracket:
    crootMass interiorBelow<1∧1<crootMass interiorAbove∧
    1-crootMass interiorBelow<1/100000∧crootMass interiorAbove-1<1/100000 ∧
    interiorBelow.card=265∧interiorAbove.card=265 := by decide +kernel

#print axioms interior_geometry
#print axioms interior_digits
#print axioms interior_bracket
end
end Erdos287
