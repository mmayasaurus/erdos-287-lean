import Mathlib.Tactic
import JointSwitchFixture
open scoped BigOperators
namespace MultiBackgroundDecoder

def coreWeights : Fin 6→ℕ := ![608435100,382444920,262462200,191222460,145495350,114406600]
def coreN (m : Fin 64) : ℕ := ∑ i : Fin 6,if m.val.testBit i.val then coreWeights i else 0
def outsideBase : Fin 3→ℕ := ![80238745553,81354209903,90277924703]
def targetPair (b : Fin 3) : ℕ×ℕ :=
    ((80313433200+29-outsideBase b%29)%29,
     (80313433200+37-outsideBase b%37)%37)
def targets : Finset (ℕ×ℕ) := Finset.univ.image targetPair
def reachable : Finset (ℕ×ℕ) := Finset.univ.image fun m : Fin 64 => (coreN m%29,coreN m%37)
theorem target_values : targets={(3,2),(5,34),(21,31)} := by decide +kernel
theorem joint_disjoint : Disjoint targets reachable := by decide +kernel
theorem each_background_separate_feasible : ∀ b : Fin 3,
    (∃ m : Fin 64,coreN m%29=(targetPair b).1) ∧
    (∃ m : Fin 64,coreN m%37=(targetPair b).2) := by decide +kernel
theorem no_background_mass (b : Fin 3) (m : Fin 64) :
    outsideBase b+coreN m≠80313433200 := by
  intro h
  have h29 : coreN m%29=(targetPair b).1 := by
    unfold targetPair
    have hh:=congrArg (fun n : ℕ=>n%29) h
    rw [Nat.add_mod] at hh
    omega
  have h37 : coreN m%37=(targetPair b).2 := by
    unfold targetPair
    have hh:=congrArg (fun n : ℕ=>n%37) h
    rw [Nat.add_mod] at hh
    omega
  have hm : targetPair b∈reachable := by
    apply Finset.mem_image.mpr
    exact ⟨m,Finset.mem_univ _,Prod.ext h29 h37⟩
  exact Finset.disjoint_left.mp joint_disjoint (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩) hm

def denomList (b : Fin 3) (m : Fin 64) : List ℕ :=
    (List.range' 7 22).filter fun d =>
      if d=8 then b.val≠0 else if d=9 then b.val≠1 else
      if d%3=1 then true else if d%3=2 then m.val.testBit ((d-11)/3)
      else !(m.val.testBit ((d-12)/3))

theorem gap_valid : ∀ b : Fin 3,∀ m : Fin 64,
    (denomList b m).head?=some 7 ∧ (denomList b m).getLast?=some 28 ∧
    (denomList b m).IsChain (fun a b=>a<b ∧ b≤a+2) := by decide +kernel
theorem actual_mass : ∀ b : Fin 3,∀ m : Fin 64,
    (80313433200:ℚ)*((denomList b m).map fun d=>(1:ℚ)/d).sum =
    ((outsideBase b+coreN m:ℕ):ℚ) := by decide +kernel
theorem branch_excluded (b : Fin 3) (m : Fin 64) :
    ((denomList b m).map fun d=>(1:ℚ)/d).sum≠1 := by
  intro h
  have he:=actual_mass b m
  rw [h,mul_one] at he
  exact no_background_mass b m (by exact_mod_cast he.symm)

#print axioms branch_excluded
#print axioms joint_disjoint
#print axioms each_background_separate_feasible
end MultiBackgroundDecoder
