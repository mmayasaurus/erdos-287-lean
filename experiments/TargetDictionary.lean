import Mathlib.Tactic
import ComposedBackground
open scoped BigOperators
namespace TargetDictionary

/-- If the first coordinate is injective, a dictionary matching it
has at most one witness, and testing the second coordinate is exact. -/
theorem lookup_exact {X G H : Type*} (f : X→G) (g : X→H)
    (lookup : G→Option X) (hf : Function.Injective f)
    (hsound : ∀ t x, lookup t=some x → f x=t)
    (hcomplete : ∀ x, lookup (f x)=some x)
    (a : G) (b : H) :
    (∃ x, f x=a ∧ g x=b) ↔ ∃ x, lookup a=some x ∧ g x=b := by
  constructor
  · rintro ⟨x,rfl,h⟩
    exact ⟨x,hcomplete x,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hsound a x hx,h⟩

theorem injective_capacity {X G : Type*} [Fintype X] [Fintype G]
    (f : X→G) (h : Function.Injective f) :
    Fintype.card X≤Fintype.card G := Fintype.card_le_of_injective f h

def coreWeights : Fin 4 → ℕ := ![1115464350,608435100,382444920,262462200]
def coreN (m : Fin 16) : ℕ := ∑ i : Fin 4, if m.val.testBit i.val then coreWeights i else 0
def outside0 : Fin 3 → ℕ := ![0,191222460,4015671660]
def outside1 : Fin 3 → ℕ := ![0,145495350,3491888400]
def outside2 : Fin 3 → ℕ := ![0,114406600,3088978200]
def base (a b c : Fin 3) := 80238745553 + outside0 a + outside1 b + outside2 c
def targetPair (a b c : Fin 3) : ℕ×ℕ :=
    ((80313433200+53-base a b c%53)%53, (80313433200+29-base a b c%29)%29)
def f (m : Fin 16) : Fin 53 := ⟨coreN m%53, Nat.mod_lt _ (by decide)⟩
def lookup (t : Fin 53) : Option (Fin 16) := (List.finRange 16).find? fun m=>f m=t

theorem first_injective : ∀ m n, f m=f n → m=n := by decide +kernel
theorem dictionary_sound : ∀ t x, lookup t=some x → f x=t := by decide +kernel
theorem dictionary_complete : ∀ x, lookup (f x)=some x := by decide +kernel

def lookupTarget (a b c : Fin 3) : Option (Fin 16) :=
    lookup ⟨(targetPair a b c).1,by exact Nat.mod_lt _ (by decide)⟩
def candidates : Finset (Fin 3×Fin 3×Fin 3) :=
    Finset.univ.filter fun abc => (lookupTarget abc.1 abc.2.1 abc.2.2).isSome

theorem eleven_candidates : candidates.card=11 := by decide +kernel
theorem residual_reject : ∀ a b c : Fin 3,∀ m : Fin 16,
    lookupTarget a b c=some m → coreN m%29≠(targetPair a b c).2 := by decide +kernel

theorem no_background_mass (a b c : Fin 3) (m : Fin 16) :
    base a b c+coreN m ≠80313433200 := by
  intro h
  have h53 : coreN m%53=(targetPair a b c).1 := by
    unfold targetPair
    have hh:=congrArg (fun n : ℕ=>n%53) h
    rw [Nat.add_mod] at hh
    omega
  have h29 : coreN m%29=(targetPair a b c).2 := by
    unfold targetPair
    have hh:=congrArg (fun n : ℕ=>n%29) h
    rw [Nat.add_mod] at hh
    omega
  have he : f m=⟨(targetPair a b c).1,by exact Nat.mod_lt _ (by decide)⟩ := Fin.ext h53
  have hl : lookupTarget a b c=some m := by
    unfold lookupTarget
    rw [←he]
    exact dictionary_complete m
  exact residual_reject a b c m hl h29

def denomList (a b c : Fin 3) (m : Fin 16) : List ℕ :=
    (List.range' 7 22).filter fun d =>
      if d=20 then a.val≠0 else if d=21 then a.val≠1 else
      if d=23 then b.val≠0 else if d=24 then b.val≠1 else
      if d=26 then c.val≠0 else if d=27 then c.val≠1 else
      if d%3=1 then true else if d%3=2 then m.val.testBit ((d-8)/3)
      else !(m.val.testBit ((d-9)/3))
set_option maxRecDepth 100000 in
theorem gap_valid : ∀ a b c : Fin 3,∀ m : Fin 16,
    (denomList a b c m).head?=some 7 ∧ (denomList a b c m).getLast?=some 28 ∧
    (denomList a b c m).IsChain (fun a b=>a<b ∧ b≤a+2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_mass : ∀ a b c : Fin 3,∀ m : Fin 16,
    (80313433200:ℚ)*((denomList a b c m).map fun d=>(1:ℚ)/d).sum =
    ((base a b c+coreN m:ℕ):ℚ) := by decide +kernel

theorem branch_excluded (a b c : Fin 3) (m : Fin 16) :
    ((denomList a b c m).map fun d=>(1:ℚ)/d).sum≠1 := by
  intro h
  have he:=actual_mass a b c m
  rw [h,mul_one] at he
  exact no_background_mass a b c m (by exact_mod_cast he.symm)

#print axioms lookup_exact
#print axioms injective_capacity
#print axioms eleven_candidates
#print axioms branch_excluded
end TargetDictionary
