module
public import SizeMassCertificate
@[expose] public section
namespace Erdos287
/-- Memoize the proven functional recurrence at each step. -/
def denseMass (p : Nat) (ws : List Nat) : Array (Array (Option (Nat×Nat))) :=
  match ws with
  | [] => (Array.range p).map (fun r => #[zeroMass r 0])
  | w::vs =>
    let T := arrayMassTable (denseMass p vs)
    (Array.range p).map (fun r => (Array.range (vs.length+2)).map (nextMass p w T r))
/-- Lookup outside the stored size dimension is empty. -/
theorem denseMass_size (p : Nat) (ws : List Nat) (r s : Nat) (hs : ws.length<s) :
    arrayMassTable (denseMass p ws) r s=none := by
  cases ws with
  | nil =>
    simp [denseMass,arrayMassTable]
    cases h : (Array.range p)[r]? with
    | none => simp
    | some i =>
      simp only [Option.map_some,Option.getD_some]
      rw [Array.getElem?_eq_none (by simp at hs ⊢; omega)]
      rfl
  | cons w vs =>
    simp [denseMass,arrayMassTable]
    cases h : (Array.range p)[r]? with
    | none => simp
    | some i =>
      simp only [Option.map_some,Option.getD_some]
      rw [Array.getElem?_eq_none (by simp at hs ⊢; omega)]
      rfl
end Erdos287
namespace Erdos287
theorem denseMass_range (p : Nat) (ws : List Nat) (r s : Nat) (hr : p≤r) :
    arrayMassTable (denseMass p ws) r s=none := by
  have h : (Array.range p)[r]?=none := Array.getElem?_eq_none (by simpa using hr)
  cases ws <;> simp [denseMass,arrayMassTable,h]

theorem computeMass_size (p : Nat) (ws : List Nat) (r s : Nat) (hs : ws.length<s) :
    computeMass p ws r s=none := by
  induction ws generalizing r s with
  | nil =>
    have h : s≠0 := by simp at hs; omega
    simp [computeMass,zeroMass,h]
  | cons w vs ih =>
    simp only [computeMass,stepMass]
    split
    · unfold nextMass
      have h : vs.length<s := by simp at hs; omega
      rw [ih r s h]
      cases s with
      | zero => simp at hs
      | succ t =>
        simp [takeMass,ih _ t (by simp at hs; omega),massMerge]
    · rfl

theorem denseMass_eq (p : Nat) (hp : 0<p) (ws : List Nat) :
    arrayMassTable (denseMass p ws)=computeMass p ws := by
  funext r s
  by_cases hr : r<p
  · by_cases hs : s≤ws.length
    · induction ws generalizing r s with
      | nil =>
        have h : s=0 := by simp at hs; omega
        subst s
        simp [denseMass,arrayMassTable,computeMass,Array.getElem?_range,hr]
      | cons w vs ih =>
        have hall : arrayMassTable (denseMass p vs)=computeMass p vs := by
          funext r s
          by_cases h1 : r<p
          · by_cases h2 : s≤vs.length
            · exact ih r s h1 h2
            · rw [denseMass_size p vs r s (by omega),computeMass_size p vs r s (by omega)]
          · rw [denseMass_range p vs r s (by omega)]
            cases vs <;> simp_all [computeMass,stepMass,zeroMass] <;> omega
        have hlen : s<vs.length+2 := by simp at hs; omega
        simp [denseMass,arrayMassTable,computeMass,stepMass,Array.getElem?_range,hr,hlen,hall]
    · rw [denseMass_size p ws r s (by omega),computeMass_size p ws r s (by omega)]
  · rw [denseMass_range p ws r s (by omega)]
    cases ws <;> simp_all [computeMass,stepMass,zeroMass] <;> omega
#print axioms denseMass_eq
end Erdos287
namespace Erdos287
theorem denseMass_sound (p : Nat) (hp : 0<p) (ws : List Nat) :
    ∀ x∈subsetSumSize ws,massCovered (arrayMassTable (denseMass p ws)) p x.1 x.2 := by
  rw [denseMass_eq p hp ws]
  exact computeMass_sound p hp ws

-- Use the exact lcm of 1..36 for integer reciprocal weights.
def mass449Exact : List Nat := (List.range' 1 36).map (144403552893600/·)
def mass449ZeroClasses := (Array.range 37).map (arrayMassTable (denseMass 449 mass449Exact) 0)
end Erdos287

#print axioms Erdos287.denseMass_sound
