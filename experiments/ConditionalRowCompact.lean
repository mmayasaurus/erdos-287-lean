module
public import ConditionalRowMass
@[expose] public section
namespace Erdos287
/-- Drop the cardinality dimension entirely when only the maximum
mass under a residue condition matters. -/
abbrev CompactMass := Nat → Option Nat

def maxMerge (a b : Option Nat) : Option Nat :=
  match a,b with
  | none,b=>b
  | a,none=>a
  | some x,some y=>some (max x y)

def compactTake (p w : Nat) (T : CompactMass) (r : Nat) : Option Nat :=
  (T ((r+p-w%p)%p)).map (w+·)

def compactStep (p w : Nat) (f : Bool) (T : CompactMass) : CompactMass :=
  fun r=>if r<p then if f then compactTake p w T r else maxMerge (T r) (compactTake p w T r) else none

def compactMass (p : Nat) : List (Nat×Bool) → CompactMass
  | [] => fun r=>if r=0 then some 0 else none
  | (w,f)::ws => compactStep p w f (compactMass p ws)

theorem maxMerge_left (a b : Option Nat) (v : Nat) (h : a=some v) :
    ∃ u,maxMerge a b=some u ∧ v≤u := by
  subst a
  cases b with
  | none => exact ⟨v,rfl,by omega⟩
  | some z => exact ⟨max v z,rfl,Nat.le_max_left _ _⟩
theorem maxMerge_right (a b : Option Nat) (v : Nat) (h : b=some v) :
    ∃ u,maxMerge a b=some u ∧ v≤u := by
  subst b
  cases a with
  | none => exact ⟨v,rfl,by omega⟩
  | some z => exact ⟨max z v,rfl,Nat.le_max_right _ _⟩

theorem residue_pullback (p w m : Nat) (hp : 0<p) :
    ((w+m)%p+p-w%p)%p=m%p := by
  have hr := Nat.mod_lt m hp
  have hw := Nat.mod_lt w hp
  rw [Nat.add_mod w m]
  by_cases hlt : w%p+m%p<p
  · rw [Nat.mod_eq_of_lt hlt]
    have e : w%p+m%p+p-w%p=m%p+p := by omega
    rw [e,Nat.add_mod,Nat.mod_self,Nat.mod_eq_of_lt hr,Nat.add_zero,Nat.mod_eq_of_lt hr]
  · have hsum : w%p+m%p<2*p := by omega
    rw [Nat.mod_eq_sub_mod (by omega : p≤w%p+m%p),Nat.mod_eq_of_lt (by omega : w%p+m%p-p<p)]
    have e : w%p+m%p-p+p-w%p=m%p := by omega
    rw [e,Nat.mod_eq_of_lt hr]

theorem compactMass_sound (p : Nat) (hp : 0<p) (ws : List (Nat×Bool)) :
    ∀ x∈conditionalSums ws,∃ u,compactMass p ws (x.1%p)=some u ∧ x.1≤u := by
  induction ws with
  | nil =>
    intro x hx; simp [conditionalSums] at hx;subst x
    exact ⟨0,by simp [compactMass],by simp⟩
  | cons wf ws ih =>
    obtain ⟨w,f⟩:=wf
    have take (y : Nat×Nat) (hy : y∈conditionalSums ws) :
        ∃ u,compactTake p w (compactMass p ws) ((w+y.1)%p)=some u ∧ w+y.1≤u := by
      obtain ⟨u,hu,hv⟩ := ih y hy
      exact ⟨w+u,by simp [compactTake,residue_pullback p w y.1 hp,hu],by omega⟩
    intro x hx
    cases f
    · simp [conditionalSums] at hx
      rcases hx with hx|hx
      · obtain ⟨u,hu,hv⟩ := ih x hx
        obtain ⟨v,ht,hvu⟩ := maxMerge_left _ _ u hu
        exact ⟨v,by simpa [compactMass,compactStep,Nat.mod_lt _ hp] using ht,hv.trans hvu⟩
      · obtain ⟨a,b,hy,rfl⟩ := hx
        let y := (a,b)
        obtain ⟨u,hu,hv⟩ := take y hy
        obtain ⟨v,ht,hvu⟩ := maxMerge_right _ _ u hu
        exact ⟨v,by simpa [compactMass,compactStep,Nat.mod_lt _ hp] using ht,hv.trans hvu⟩
    · simp [conditionalSums] at hx
      obtain ⟨a,b,hy,rfl⟩ := hx
      let y := (a,b)
      obtain ⟨u,hu,hv⟩ := take y hy
      exact ⟨u,by simpa [compactMass,compactStep,Nat.mod_lt _ hp] using hu,hv⟩
#print axioms compactMass_sound
end Erdos287
