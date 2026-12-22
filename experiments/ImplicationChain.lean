module
public import RosaBox
@[expose] public section
namespace Erdos287
/-- An omission at an interior site forces either adjacent site to be present. -/
theorem neighbor_kept_of_omitted (xs : List Nat) (hg : smallGaps xs)
    (a b : Nat) (hab : a + 1 = b ∨ b + 1 = a)
    (hl : ∃ d ∈ xs, d < min a b) (hr : ∃ d ∈ xs, max a b < d)
    (ha : a ∉ xs) : b ∈ xs := by
  by_cases hb : b ∈ xs
  · exact hb
  · exfalso
    rcases hab with h | h
    · have hle : a ≤ b := by omega
      rw [Nat.min_eq_left hle] at hl
      rw [Nat.max_eq_right hle] at hr
      subst b
      exact no_internal_two_omissions xs a hg hl hr ha hb
    · have hle : b ≤ a := by omega
      rw [Nat.min_eq_right hle] at hl
      rw [Nat.max_eq_left hle] at hr
      subst a
      exact no_internal_two_omissions xs b hg hl hr hb ha

/-- Each step sends an omitted site to an adjacent kept site,
which in turn forces another site omitted. -/
def RowImplication (xs : List Nat) (a c : Nat) : Prop :=
  ∃ b, (a + 1 = b ∨ b + 1 = a) ∧
    (∃ d ∈ xs, d < min a b) ∧ (∃ d ∈ xs, max a b < d) ∧
    (b ∈ xs → c ∉ xs)

theorem rowImplication_propagates (xs : List Nat) (hg : smallGaps xs)
    {a c : Nat} (h : RowImplication xs a c) (ha : a ∉ xs) : c ∉ xs := by
  obtain ⟨b,hab,hl,hr,hbc⟩ := h
  exact hbc (neighbor_kept_of_omitted xs hg a b hab hl hr ha)

def HasRowChain (xs : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, c :: cs => RowImplication xs a c ∧ HasRowChain xs c cs

/-- The same argument composes along an arbitrarily long finite directed path. -/
theorem omission_chain (xs : List Nat) (hg : smallGaps xs)
    (a : Nat) (path : List Nat)
    (hpath : HasRowChain xs a path)
    (ha : a ∉ xs) : ∀ v ∈ a :: path, v ∉ xs := by
  induction path generalizing a with
  | nil => simp_all
  | cons c cs ih =>
    have hstep : RowImplication xs a c ∧ HasRowChain xs c cs := hpath
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact ha
    · exact ih c hstep.2 (rowImplication_propagates xs hg hstep.1 ha) v hmem

#print axioms omission_chain
end Erdos287
