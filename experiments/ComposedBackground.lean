import Mathlib.Tactic
open scoped BigOperators
namespace ComposedBackground

/-- Exact outside menus compose under addition, with duplicates removed. -/
def compose {G : Type*} [DecidableEq G] [Add G] (A B : Finset G) : Finset G :=
  (A ×ˢ B).image fun ab => ab.1 + ab.2

theorem mem_compose {G : Type*} [DecidableEq G] [Add G]
    (A B : Finset G) (t : G) :
    t ∈ compose A B ↔ ∃ a ∈ A, ∃ b ∈ B, a+b=t := by
  simp only [compose, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,he⟩
    exact ⟨a,ha,b,hb,he⟩
  · rintro ⟨a,ha,b,hb,he⟩
    exact ⟨(a,b),⟨ha,hb⟩,he⟩

def total {G : Type*} [DecidableEq G] [AddMonoid G] : List (Finset G) → Finset G
  | [] => {0}
  | A::as => compose A (total as)

theorem total_exact {G : Type*} [DecidableEq G] [AddMonoid G]
    (as : List (Finset G)) (t:G) :
    t ∈ total as ↔ ∃ xs : List G, List.Forall₂ (fun x A => x ∈ A) xs as ∧ xs.sum=t := by
  induction as generalizing t with
  | nil =>
    simp [total,eq_comm]
  | cons A as ih =>
    rw [total,mem_compose]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩
      obtain ⟨xs,hxs,hs⟩ := (ih b).mp hb
      exact ⟨a::xs,List.Forall₂.cons ha hxs,by simpa [hs] using he⟩
    · rintro ⟨xs,hxs,he⟩
      cases hxs with
      | cons ha ht =>
        exact ⟨_,ha,_,(ih _).mpr ⟨_,ht,rfl⟩,he⟩

theorem total_card {G : Type*} [Fintype G] [DecidableEq G] [AddMonoid G]
    (as : List (Finset G)) : (total as).card ≤ Fintype.card G :=
  Finset.card_le_univ _

def coreWeights : Fin 5 → ℕ := ![1115464350,608435100,382444920,262462200,191222460]
def coreN (m : Fin 32) : ℕ := ∑ i : Fin 5, if m.val.testBit i.val then coreWeights i else 0
def outside1 : Fin 3 → ℕ := ![0,145495350,3491888400]
def outside2 : Fin 3 → ℕ := ![0,114406600,3088978200]
def base (a b : Fin 3) := 80238745553 + outside1 a + outside2 b
def targetPair (a b : Fin 3) : ℕ×ℕ :=
    ((80313433200+31-base a b%31)%31, (80313433200+37-base a b%37)%37)
def reachable : Finset (ℕ×ℕ) := Finset.univ.image fun m : Fin 32 => (coreN m%31,coreN m%37)
def targets : Finset (ℕ×ℕ) := (Finset.univ : Finset (Fin 3 × Fin 3)).image fun ab => targetPair ab.1 ab.2

theorem joint_disjoint : Disjoint targets reachable := by decide +kernel
theorem each_background_separate_feasible : ∀ a b : Fin 3,
    (∃ m : Fin 32,coreN m%31=(targetPair a b).1) ∧
    (∃ m : Fin 32,coreN m%37=(targetPair a b).2) := by decide +kernel

theorem no_background_mass (a b : Fin 3) (m : Fin 32) :
    base a b+coreN m ≠80313433200 := by
  intro h
  have h31 : coreN m%31=(targetPair a b).1 := by
    unfold targetPair
    have hh:=congrArg (fun n : ℕ=>n%31) h
    rw [Nat.add_mod] at hh
    omega
  have h37 : coreN m%37=(targetPair a b).2 := by
    unfold targetPair
    have hh:=congrArg (fun n : ℕ=>n%37) h
    rw [Nat.add_mod] at hh
    omega
  exact Finset.disjoint_left.mp joint_disjoint
    (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩)
    (Finset.mem_image.mpr ⟨m,Finset.mem_univ _,Prod.ext h31 h37⟩)

def denomList (a b : Fin 3) (m : Fin 32) : List ℕ :=
    (List.range' 7 22).filter fun d =>
      if d=23 then a.val≠0 else if d=24 then a.val≠1 else
      if d=26 then b.val≠0 else if d=27 then b.val≠1 else
      if d%3=1 then true else if d%3=2 then m.val.testBit ((d-8)/3)
      else !(m.val.testBit ((d-9)/3))
set_option maxRecDepth 100000 in
theorem gap_valid : ∀ a b : Fin 3,∀ m : Fin 32,
    (denomList a b m).head?=some 7 ∧ (denomList a b m).getLast?=some 28 ∧
    (denomList a b m).IsChain (fun a b=>a<b ∧ b≤a+2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_mass : ∀ a b : Fin 3,∀ m : Fin 32,
    (80313433200:ℚ)*((denomList a b m).map fun d=>(1:ℚ)/d).sum =
    ((base a b+coreN m:ℕ):ℚ) := by decide +kernel

theorem branch_excluded (a b : Fin 3) (m : Fin 32) :
    ((denomList a b m).map fun d=>(1:ℚ)/d).sum≠1 := by
  intro h
  have he:=actual_mass a b m
  rw [h,mul_one] at he
  exact no_background_mass a b m (by exact_mod_cast he.symm)

#print axioms total_exact
#print axioms total_card
#print axioms branch_excluded
#print axioms joint_disjoint
#print axioms each_background_separate_feasible
end ComposedBackground
