import SignedComponent100
import ProjectedFive625Gap
open scoped BigOperators
namespace SignedComponent100
def switches (x : Fin 7→Bool) : List ℕ := List.ofFn fun i : Fin 7=>if x i then start i else start i+1
def unsorted (x : Fin 7→Bool) : List ℕ := fixed++switches x
def ordered (x : Fin 7→Bool) : List ℕ := (List.range' 23 78).filter
  (fun n=>decide (n∉[28,30,36,41,44,49,55,57,59,61,63,65,68,70,72,74,79,81] ∧
    (n=76→x 0=true)∧(n=77→x 0=false)∧
    (n=38→x 1=true)∧(n=39→x 1=false)∧
    (n=32→x 2=true)∧(n=33→x 2=false)∧
    (n=87→x 3=true)∧(n=88→x 3=false)∧
    (n=94→x 4=true)∧(n=95→x 4=false)∧
    (n=25→x 5=true)∧(n=26→x 5=false)∧
    (n=51→x 6=true)∧(n=52→x 6=false)))
def gapb : List ℕ → Bool
  | [] | [_] => true
  | a::b::xs => decide (a<b ∧ b≤a+2) && gapb (b::xs)
theorem gapb_sound : ∀ L : List ℕ, gapb L=true → Erdos287.smallGaps L
  | [], _ => trivial
  | [_], _ => trivial
  | a::b::xs, h => by
    simp only [gapb,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,gapb_sound (b::xs) h.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_valid (x : Fin 7→Bool) : Erdos287.smallGaps (ordered x) := by
  apply gapb_sound
  have h : ∀ a b c d e f g : Bool, gapb (ordered ![a,b,c,d,e,f,g])=true := by decide +kernel
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem permutation (x : Fin 7→Bool) : (ordered x).Perm (unsorted x) := by
  have h : ∀ a b c d e f g : Bool,(ordered ![a,b,c,d,e,f,g]).Perm (unsorted ![a,b,c,d,e,f,g]) := by decide +kernel
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _ _ _ _
theorem actual_mass (x : Fin 7→Bool) : ((ordered x).map fun d : ℕ=>(1:ℚ)/d).sum=termSum x := by
  rw [((permutation x).map (fun d : ℕ=>(1:ℚ)/d)).sum_eq]
  unfold unsorted switches termSum
  rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply]
  split_ifs <;> rfl
theorem actual_exclusion (x : Fin 7→Bool) : ((ordered x).map fun d : ℕ=>(1:ℚ)/d).sum≠1 := by
  rw [actual_mass]
  exact exact_exclusion x
#print axioms gap_valid
#print axioms actual_exclusion
end SignedComponent100
