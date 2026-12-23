module
public import SizeMassCertificate
@[expose] public section
namespace Erdos287
/-- Mark required items by Boolean flags. The optional branch is
disabled on a forced item, so no exponential enumeration is needed
to certify a conditional mass bound. -/
def conditionalSums : List (Nat×Bool) → List (Nat×Nat)
  | [] => [(0,0)]
  | (w,f)::ws =>
    let tail := conditionalSums ws
    let take := tail.map (fun x=>(w+x.1,x.2+1))
    if f then take else tail++take

def conditionalMass (p : Nat) : List (Nat×Bool) → MassTable
  | [] => zeroMass
  | (w,f)::ws =>
    fun r s=>if r<p then
      if f then takeMass p w (conditionalMass p ws) r s
      else nextMass p w (conditionalMass p ws) r s
    else none

theorem conditionalMass_range (p : Nat) (hp : 0<p) (ws : List (Nat×Bool)) :
    ∀ r s l u,conditionalMass p ws r s=some (l,u) → r<p := by
  cases ws with
  | nil =>
    intro r s l u h
    simp [conditionalMass,zeroMass] at h; omega
  | cons wf ws =>
    obtain ⟨w,f⟩:=wf
    intro r s l u h
    simp only [conditionalMass] at h
    split at h <;> simp_all

theorem conditionalMass_sound (p : Nat) (hp : 0<p) (ws : List (Nat×Bool)) :
    ∀ x∈conditionalSums ws,massCovered (conditionalMass p ws) p x.1 x.2 := by
  induction ws with
  | nil =>
    intro x hx
    simp [conditionalSums] at hx
    subst x
    exact ⟨0,0,by simp [conditionalMass,zeroMass],by simp,by simp⟩
  | cons wf ws ih =>
    obtain ⟨w,f⟩:=wf
    intro x hx
    have hs := nextMass_step p w hp (conditionalMass p ws) (conditionalMass_range p hp ws)
    cases f
    · simp [conditionalSums] at hx
      rcases hx with hx|hx
      · obtain ⟨l,u,ht,hl,hu⟩ := (mass_step_sound p w _ _ hs _ _ (ih x hx)).1
        exact ⟨l,u,by simpa [conditionalMass,Nat.mod_lt _ hp] using ht,hl,hu⟩
      · obtain ⟨a,b,hy,rfl⟩ := hx
        let y := (a,b)
        obtain ⟨l,u,ht,hl,hu⟩ := (mass_step_sound p w _ _ hs _ _ (ih y hy)).2
        exact ⟨l,u,by simpa [conditionalMass,Nat.mod_lt _ hp] using ht,hl,hu⟩
    · simp [conditionalSums] at hx
      obtain ⟨a,b,hy,rfl⟩ := hx
      let y := (a,b)
      obtain ⟨l,u,ht,hl,hu⟩ := ih y hy
      have hr := Nat.mod_lt y.1 hp
      have hw := Nat.mod_lt w hp
      have he : (((w+y.1)%p+p-w%p)%p)=y.1%p := by
        rw [Nat.add_mod w y.1]
        by_cases hlt : w%p+y.1%p<p
        · rw [Nat.mod_eq_of_lt hlt]
          have e : w%p+y.1%p+p-w%p=y.1%p+p := by omega
          rw [e,Nat.add_mod,Nat.mod_self,Nat.mod_eq_of_lt hr,Nat.add_zero,Nat.mod_eq_of_lt hr]
        · have hsum : w%p+y.1%p<2*p := by omega
          rw [Nat.mod_eq_sub_mod (by omega : p≤w%p+y.1%p),Nat.mod_eq_of_lt (by omega : w%p+y.1%p-p<p)]
          have e : w%p+y.1%p-p+p-w%p=y.1%p := by omega
          rw [e,Nat.mod_eq_of_lt hr]
      change l≤a at hl
      change a≤u at hu
      change ((w+a)%p+p-w%p)%p=a%p at he
      change conditionalMass p ws (a%p) b=some (l,u) at ht
      refine ⟨w+l,w+u,?_,by omega,by omega⟩
      simp [conditionalMass,Nat.mod_lt _ hp,takeMass,he,ht]
#print axioms conditionalMass_sound
end Erdos287
