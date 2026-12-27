import HighRowMassTarget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
def highCascadeA41 : Finset ℕ := {7,11,13,15,19,21}
def highCascadeA47 : Finset ℕ := {5,7,11,13,19}
def highCascadeA59 : Finset ℕ := {5,13,15}
-- use exact filtered menus to recover the actual unique masks
theorem highCascade_recover41 :
    (highCascadeMasks 41).filter (fun A=>highCascadeMass 41 A=6768533/232792560)={highCascadeA41} := by decide +kernel
theorem highCascade_recover47 :
    (highCascadeMasks 47).filter (fun A=>highCascadeMass 47 A=6081359/232792560)={highCascadeA47} := by decide +kernel
theorem highCascade_recover59 :
    (highCascadeMasks 59).filter (fun A=>highCascadeMass 59 A=4498098/232792560)={highCascadeA59} := by decide +kernel

theorem highCascade_actual_masks (A:ℕ→Finset ℕ)
    (ha:∀ p∈highCascadeRows,A p∈highCascadeMasks p)
    (ht:∑ p∈highCascadeRows,highCascadeMass p (A p)=highCascadeTarget) :
    A 41=highCascadeA41 ∧ A 47=highCascadeA47 ∧ A 59=highCascadeA59 := by
  have hc:=highCascade_unique_masses (fun p=>highCascadeMass p (A p))
    (fun p hp=>Finset.mem_image.mpr ⟨A p,ha p hp,rfl⟩) ht
  have h41:A 41∈(highCascadeMasks 41).filter (fun A=>highCascadeMass 41 A=6768533/232792560):=Finset.mem_filter.mpr ⟨ha 41 (by decide),hc.1⟩
  have h47:A 47∈(highCascadeMasks 47).filter (fun A=>highCascadeMass 47 A=6081359/232792560):=Finset.mem_filter.mpr ⟨ha 47 (by decide),hc.2.1⟩
  have h59:A 59∈(highCascadeMasks 59).filter (fun A=>highCascadeMass 59 A=4498098/232792560):=Finset.mem_filter.mpr ⟨ha 59 (by decide),hc.2.2⟩
  rw [highCascade_recover41] at h41
  rw [highCascade_recover47] at h47
  rw [highCascade_recover59] at h59
  simpa only [Finset.mem_singleton] using And.intro h41 (And.intro h47 h59)

def highCascadeWitness (p:ℕ) : Finset ℕ :=
  if p=41 then highCascadeA41 else if p=47 then highCascadeA47 else highCascadeA59
theorem highCascade_witness_pass (p:ℕ) (hp:p∈highCascadeRows) :
    highCascadeWitness p∈highCascadeMasks p := by
  have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
  rcases hp' with rfl|rfl|rfl <;> decide +kernel
theorem highCascade_witness_target :
    ∑ p∈highCascadeRows,highCascadeMass p (highCascadeWitness p)=highCascadeTarget := by decide +kernel

#print axioms highCascade_actual_masks
#print axioms highCascade_witness_pass
#print axioms highCascade_witness_target
end Erdos287
