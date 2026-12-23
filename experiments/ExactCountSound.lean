module
public import DeletionCountDP
@[expose] public section
namespace Erdos287
/-- A list with multiplicity: equal sums from distinct subsets appear
separately. -/
def allSubsetSums : List Nat → List Nat
  | [] => [0]
  | w::ws => allSubsetSums ws ++ (allSubsetSums ws).map (w+·)
def residueCount (p r : Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun x => x%p==r%p)).length
theorem residue_shift (p w r x : Nat) (hp : 0<p) :
    (w+x)%p=r%p ↔ x%p=(p+r%p-w%p)%p := by
  have hw := Nat.mod_lt w hp
  have hr := Nat.mod_lt r hp
  have hx := Nat.mod_lt x hp
  rw [←Nat.mod_add_mod]
  rw [←Nat.add_mod_mod]
  by_cases h : w%p+x%p<p
  · rw [Nat.mod_eq_of_lt h]
    by_cases hh : w%p≤r%p
    · have he : p+r%p-w%p=p+(r%p-w%p) := by omega
      rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : r%p-w%p<p)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : p+r%p-w%p<p)]
      omega
  · have he : w%p+x%p=p+(w%p+x%p-p) := by omega
    rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : w%p+x%p-p<p)]
    by_cases hh : w%p≤r%p
    · have he' : p+r%p-w%p=p+(r%p-w%p) := by omega
      rw [he',Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : r%p-w%p<p)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : p+r%p-w%p<p)]
      omega

theorem multiplicities_sound (p : Nat) (hp : 0<p) (ws : List Nat) (r : Nat) :
    multiplicities p ws r = residueCount p r (allSubsetSums ws) := by
  induction ws generalizing r with
  | nil =>
    by_cases h : r%p=0
    · simp [multiplicities,residueCount,allSubsetSums,h]
    · have hne : 0≠r%p := Ne.symm h
      simp [multiplicities,residueCount,allSubsetSums,h,hne]
  | cons w ws ih =>
    rw [multiplicities,allSubsetSums,ih,ih]
    simp only [residueCount,List.filter_append,List.length_append,List.filter_map,List.length_map]
    congr 1
    apply congrArg List.length
    congr 1
    funext x
    have h:=residue_shift p w r x hp
    simp only [Function.comp_apply, Nat.mod_mod]
    exact Bool.eq_iff_iff.mpr (by simpa using h.symm)
#print axioms multiplicities_sound
end Erdos287
