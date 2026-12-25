import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.CauchyDavenport
open scoped BigOperators Pointwise
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
def translateSet (S : Finset G) (z : G) : Finset G := S.image fun a=>a+z
def growth (S : Finset G) (z : G) : ℕ := (translateSet S z \ S).card
theorem translate_card (S : Finset G) (z : G) : (translateSet S z).card=S.card := by
  exact Finset.card_image_of_injective _ (add_left_injective z)
theorem translate_mem (S : Finset G) (z a : G) :
    a∈translateSet S z ↔ a-z∈S := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    rw [←he,add_sub_cancel_right]
    exact hb
  · intro h
    exact Finset.mem_image.mpr ⟨a-z,h,sub_add_cancel _ _⟩
/-- Translation growth is subadditive. -/
theorem growth_subadditive (S : Finset G) (u v : G) :
    growth S (u+v)≤growth S u+growth S v := by
  let A := translateSet (translateSet S u \ S) v
  let B := translateSet S v \ S
  have hs : translateSet S (u+v) \ S ⊆ A∪B := by
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_sdiff.mp ha
    rw [translate_mem] at ha₁
    by_cases hv : a-v∈S
    · apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨(translate_mem S v a).mpr hv,ha₂⟩
    · apply Finset.mem_union_left
      apply (translate_mem _ _ _).mpr
      exact Finset.mem_sdiff.mpr ⟨(translate_mem S u (a-v)).mpr (by simpa only [sub_sub,add_comm v u] using ha₁),hv⟩
  have h := (Finset.card_le_card hs).trans (Finset.card_union_le A B)
  dsimp [A,B] at h
  rw [translate_card] at h
  exact h
#print axioms growth_subadditive
end

section
variable {p : ℕ} 
def repeatSum (T : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | n+1 => repeatSum T n + insert 0 T
theorem repeatSum_nonempty (T : Finset (ZMod p)) (n : ℕ) : (0:ZMod p)∈repeatSum T n := by
  induction n with
  | zero => simp [repeatSum]
  | succ n ih =>
      rw [repeatSum]
      exact Finset.mem_add.mpr ⟨0,ih,0,Finset.mem_insert_self _ _,by simp⟩
theorem repeatSum_card (hp : p.Prime) (T : Finset (ZMod p)) (hz : 0∉T) (n : ℕ) :
    min p (1+n*T.card) ≤ (repeatSum T n).card := by
  induction n with
  | zero => simp [repeatSum]
  | succ n ih =>
    have h := ZMod.cauchy_davenport hp (show (repeatSum T n).Nonempty from ⟨0,repeatSum_nonempty T n⟩)
      (show (insert 0 T).Nonempty from ⟨0,Finset.mem_insert_self _ _⟩)
    rw [Finset.card_insert_of_notMem hz] at h
    simp only [repeatSum,Nat.succ_mul]
    omega
theorem repeatSum_full [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (hz : 0∉T) (n : ℕ)
    (hn : p≤1+n*T.card) : repeatSum T n=Finset.univ := by
  have h := repeatSum_card hp T hz n
  rw [min_eq_left hn] at h
  apply Finset.eq_univ_of_card
  have hle := Finset.card_le_univ (repeatSum T n)
  rw [ZMod.card] at hle
  simpa [ZMod.card] using hle.antisymm h
#print axioms repeatSum_card
#print axioms repeatSum_full
end

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
/-- If S and its complement both meet all the translates, a sum of n
small-growth generators still has bounded growth. -/
theorem growth_list_bound (S : Finset G) (L : List G) (d : ℕ)
    (h : ∀ z∈L,growth S z≤d) : growth S L.sum≤L.length*d := by
  induction L with
  | nil => simp [growth,translateSet]
  | cons a L ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun z hz=>h z (by simp [hz]))
    have h₃ := growth_subadditive S a L.sum
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega
#print axioms growth_list_bound
end
