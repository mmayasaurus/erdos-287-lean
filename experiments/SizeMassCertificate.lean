module
public import SizeClassLift
@[expose] public section
namespace Erdos287
/-- Each table cell contains a lower and upper bound on mass,
indexed by residue and cardinality. Missing cells are unreachable. -/
abbrev MassTable := Nat → Nat → Option (Nat × Nat)

def massCovered (T : MassTable) (p m s : Nat) : Prop :=
  ∃ l u, T (m%p) s=some (l,u) ∧ l≤m ∧ m≤u

/-- One sparse-table transition can be checked without enumerating
the subsets it describes. The zero branch keeps a cell's envelope;
the take branch adds the incoming weight. -/
def MassStep (p w : Nat) (A B : MassTable) : Prop :=
  ∀ r s l u, A r s=some (l,u) →
    (∃ l' u',B r s=some (l',u') ∧ l'≤l ∧ u≤u') ∧
    (∃ l' u',B ((w+r)%p) (s+1)=some (l',u') ∧ l'≤w+l ∧ w+u≤u')

theorem mass_step_sound (p w : Nat) (A B : MassTable)
    (h : MassStep p w A B) (m s : Nat) (hm : massCovered A p m s) :
    massCovered B p m s ∧ massCovered B p (w+m) (s+1) := by
  obtain ⟨l,u,hA,hl,hu⟩ := hm
  obtain ⟨⟨l0,u0,h0,hl0,hu0⟩,⟨l1,u1,h1,hl1,hu1⟩⟩ := h (m%p) s l u hA
  constructor
  · exact ⟨l0,u0,h0,hl0.trans hl,hu.trans hu0⟩
  · have he : (w+m)%p=(w+m%p)%p := by rw [Nat.add_mod w m,Nat.add_mod w (m%p),Nat.mod_mod]
    exact ⟨l1,u1,by rwa [he],by omega,by omega⟩

/-- A sequence of local certificate checks proves a full exact
mass envelope for any subset size and residue. -/
theorem mass_table_sound (p : Nat) (ws : List Nat) (T : Nat → MassTable)
    (hzero : massCovered (T 0) p 0 0)
    (hstep : ∀ w vs, w::vs <:+ ws → MassStep p w (T vs.length) (T (vs.length+1))) :
    ∀ x∈subsetSumSize ws, massCovered (T ws.length) p x.1 x.2 := by
  induction ws with
  | nil =>
    intro x hx
    simp [subsetSumSize] at hx
    subst x
    exact hzero
  | cons w vs ih =>
    intro x hx
    have hstep' : ∀ w' vs', w'::vs' <:+ vs → MassStep p w' (T vs'.length) (T (vs'.length+1)) := by
      intro w' vs' hs
      exact hstep w' vs' (hs.trans (List.suffix_cons _ _))
    rw [subsetSumSize] at hx
    have hs := hstep w vs List.suffix_rfl
    rcases List.mem_append.mp hx with hx|hx
    · exact (mass_step_sound p w _ _ hs _ _ (ih hstep' x hx)).1
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (mass_step_sound p w _ _ hs _ _ (ih hstep' y hy)).2
#print axioms mass_step_sound
#print axioms mass_table_sound
end Erdos287
namespace Erdos287
theorem mass_table_excludes (p : Nat) (ws : List Nat) (T : Nat → MassTable)
    (hzero : massCovered (T 0) p 0 0)
    (hstep : ∀ w vs, w::vs <:+ ws → MassStep p w (T vs.length) (T (vs.length+1)))
    (m s : Nat)
    (hbad : ∀ l u,T ws.length (m%p) s=some (l,u) → m<l∨u<m) :
    (m,s)∉subsetSumSize ws := by
  intro hx
  obtain ⟨l,u,ht,hl,hu⟩ := mass_table_sound p ws T hzero hstep (m,s) hx
  have h := hbad l u ht
  omega
#print axioms mass_table_excludes
end Erdos287
namespace Erdos287
/-- An executable lookup implementation for a dense row-state table.
This changes only the representation of a certificate, not its meaning. -/
def arrayMassTable (T : Array (Array (Option (Nat×Nat)))) : MassTable :=
  fun r s => ((T[r]?.getD #[])[s]?).getD none
end Erdos287
namespace Erdos287
/-- Deterministic envelope merge: union of two possibilities. -/
def massMerge (a b : Option (Nat×Nat)) : Option (Nat×Nat) :=
  match a,b with
  | none,b => b
  | a,none => a
  | some (l,u),some (l',u') => some (min l l',max u u')

theorem massMerge_left (a b : Option (Nat×Nat)) (l u : Nat)
    (h : a=some (l,u)) :
    ∃ l' u',massMerge a b=some (l',u') ∧ l'≤l ∧ u≤u' := by
  subst a
  cases b with
  | none => exact ⟨l,u,rfl,by omega,by omega⟩
  | some x =>
    obtain ⟨l',u'⟩ := x
    exact ⟨min l l',max u u',rfl,Nat.min_le_left _ _,Nat.le_max_left _ _⟩

theorem massMerge_right (a b : Option (Nat×Nat)) (l u : Nat)
    (h : b=some (l,u)) :
    ∃ l' u',massMerge a b=some (l',u') ∧ l'≤l ∧ u≤u' := by
  subst b
  cases a with
  | none => exact ⟨l,u,rfl,by omega,by omega⟩
  | some x =>
    obtain ⟨l',u'⟩ := x
    exact ⟨min l' l,max u' u,rfl,Nat.min_le_right _ _,Nat.le_max_right _ _⟩

/-- Pullback of the take branch from a previous residue. -/
def takeMass (p w : Nat) (T : MassTable) (r s : Nat) : Option (Nat×Nat) :=
  match s with
  | 0 => none
  | s+1 => (T ((r+p-w%p)%p) s).map (fun x=>(w+x.1,w+x.2))

def nextMass (p w : Nat) (T : MassTable) : MassTable :=
  fun r s => massMerge (T r s) (takeMass p w T r s)

theorem nextMass_step (p w : Nat) (hp : 0<p) (T : MassTable)
    (hrange : ∀ r s l u,T r s=some (l,u) → r<p) : MassStep p w T (nextMass p w T) := by
  intro r s l u h
  have hr := hrange r s l u h
  constructor
  · exact massMerge_left _ _ l u h
  · apply massMerge_right
    simp only [takeMass]
    have he : (((w+r)%p+p-w%p)%p)=r := by
      have hw := Nat.mod_lt w hp
      rw [Nat.add_mod w r,Nat.mod_eq_of_lt hr]
      by_cases hlt : w%p+r<p
      · rw [Nat.mod_eq_of_lt hlt]
        have e : w%p+r+p-w%p=r+p := by omega
        rw [e,Nat.add_mod,Nat.mod_self,Nat.mod_eq_of_lt hr,Nat.add_zero,Nat.mod_eq_of_lt hr]
      · have hsum : w%p+r<2*p := by omega
        rw [Nat.mod_eq_sub_mod (by omega : p≤w%p+r),Nat.mod_eq_of_lt (by omega : w%p+r-p<p)]
        have e : w%p+r-p+p-w%p=r := by omega
        rw [e,Nat.mod_eq_of_lt hr]
    rw [he,h]
    rfl
#print axioms nextMass_step
end Erdos287
namespace Erdos287
/-- Zero state and executable recurrence with an explicit finite
residue range. The range guard avoids unreachable out-of-range states. -/
def zeroMass : MassTable := fun r s=>if r=0 ∧ s=0 then some (0,0) else none
def stepMass (p w : Nat) (T : MassTable) : MassTable :=
  fun r s=>if r<p then nextMass p w T r s else none

def computeMass (p : Nat) : List Nat → MassTable
  | [] => zeroMass
  | w::ws => stepMass p w (computeMass p ws)

theorem computeMass_range (p : Nat) (hp : 0<p) (ws : List Nat) :
    ∀ r s l u,computeMass p ws r s=some (l,u) → r<p := by
  cases ws with
  | nil =>
    intro r s l u h
    simp [computeMass,zeroMass] at h
    omega
  | cons w ws =>
    intro r s l u h
    simp only [computeMass,stepMass] at h
    split at h <;> simp_all

theorem computeMass_sound (p : Nat) (hp : 0<p) (ws : List Nat) :
    ∀ x∈subsetSumSize ws,massCovered (computeMass p ws) p x.1 x.2 := by
  induction ws with
  | nil =>
    intro x hx
    simp [subsetSumSize] at hx
    subst x
    exact ⟨0,0,by simp [computeMass,zeroMass],by simp,by simp⟩
  | cons w ws ih =>
    intro x hx
    rw [subsetSumSize] at hx
    have hs := nextMass_step p w hp (computeMass p ws) (computeMass_range p hp ws)
    have extend (m s : Nat) (hm : massCovered (nextMass p w (computeMass p ws)) p m s) :
        massCovered (computeMass p (w::ws)) p m s := by
      obtain ⟨l,u,ht,hl,hu⟩ := hm
      exact ⟨l,u,by simpa [computeMass,stepMass,Nat.mod_lt _ hp] using ht,hl,hu⟩
    rcases List.mem_append.mp hx with hx|hx
    · exact extend _ _ (mass_step_sound p w _ _ hs _ _ (ih x hx)).1
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact extend _ _ (mass_step_sound p w _ _ hs _ _ (ih y hy)).2
#print axioms computeMass_sound
end Erdos287
