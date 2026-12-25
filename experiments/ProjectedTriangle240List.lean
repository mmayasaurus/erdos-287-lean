import ProjectedTriangle240
import IntervalFamilyBridge
open scoped BigOperators
namespace ProjectedTriangle240
def switches (x : Fin 6→Bool) : List ℕ :=
    List.ofFn fun i : Fin 6=>if x i then start i else start i+1
def unsorted (x : Fin 6→Bool) : List ℕ := fixed++switches x
def sorted (x : Fin 6→Bool) : List ℕ := (List.range' 53 188).filter
  (fun n=>decide (n∉[54, 56, 58, 60, 62, 64, 66, 72, 74, 76, 78, 80, 82, 84, 87, 89, 97, 99, 102, 105, 107, 109, 112, 117, 120, 122, 124, 126, 128, 130, 132, 139, 141, 143, 145, 147, 149, 155, 157, 159, 161, 163, 165, 167, 169, 171, 204] ∧ (n=152→x 0=true) ∧ (n=153→x 0=false) ∧
    (n=114→x 1=true) ∧ (n=115→x 1=false) ∧
    (n=68→x 2=true) ∧ (n=69→x 2=false) ∧
    (n=135→x 3=true) ∧ (n=136→x 3=false) ∧
    (n=94→x 4=true) ∧ (n=95→x 4=false) ∧
    (n=91→x 5=true) ∧ (n=92→x 5=false)))
def gapb : List ℕ → Bool
  | [] | [_] => true
  | a::b::xs => decide (a<b ∧ b≤a+2) && gapb (b::xs)
theorem gapb_sound : ∀ L : List ℕ, gapb L=true → Erdos287.smallGaps L
  | [], _ => trivial
  | [_], _ => trivial
  | a::b::xs, h => by
    simp only [gapb,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,gapb_sound (b::xs) h.2⟩
theorem gap_valid (x : Fin 6→Bool) : Erdos287.smallGaps (sorted x) := by
  apply gapb_sound
  -- use explicit bits to avoid a noncomputable function input
  have h : ∀ a b c d e f : Bool, gapb (sorted ![a,b,c,d,e,f])=true := by decide +kernel
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ _ _
theorem permutation (x : Fin 6→Bool) : (sorted x).Perm (unsorted x) := by
  have h : ∀ a b c d e f : Bool, (sorted ![a,b,c,d,e,f]).Perm (unsorted ![a,b,c,d,e,f]) := by decide +kernel
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ _ _
theorem actual_mass (x : Fin 6→Bool) : ((sorted x).map fun d : ℕ=>(1:ℚ)/d).sum=termSum x := by
  rw [((permutation x).map (fun d : ℕ=>(1:ℚ)/d)).sum_eq]
  unfold unsorted switches termSum
  rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply]
  split_ifs <;> rfl
theorem actual_exclusion (x : Fin 6→Bool) : ((sorted x).map fun d : ℕ=>(1:ℚ)/d).sum≠1 := by
  rw [actual_mass]
  exact exact_exclusion x
#print axioms gap_valid
#print axioms actual_exclusion
end ProjectedTriangle240
