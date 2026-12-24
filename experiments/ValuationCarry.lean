module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- Digits need not lie below p: these are nonnegative layer sums
of cleared cofactors rather than base-p digits. -/
def layerValue (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | u::U => u + p * layerValue p U

/-- Carry chain expresses exact cancellation at every precision.
The final carry is left in terminal layer instead of being discarded. -/
def carryChain (p : ℕ) (C : ℕ) : List ℕ → ℕ → Prop
  | [], B => C=B
  | u::U, B => ∃ C' : ℕ, C+u=p*C' ∧ carryChain p C' U B

theorem carryChain_of_exact (p : ℕ) (U : List ℕ) (C B : ℕ)
    (hp : 0 < p) (he : C + layerValue p U = p^U.length * B) :
    carryChain p C U B := by
  induction U generalizing C with
  | nil => simpa [layerValue,carryChain] using he
  | cons u U ih =>
    have h' : C+u+p*layerValue p U = p*(p^U.length*B) := by
      simpa [layerValue, List.length_cons, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc] using he
    have hdiv : p ∣ (C+u)+p*layerValue p U := by rw [h']; exact Nat.dvd_mul_right p _
    have hd : p ∣ C+u := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p _)).mpr hdiv
    obtain ⟨c,hc⟩ := hd
    refine ⟨c, hc, ih c ?_⟩
    rw [hc, ← Nat.mul_add] at h'
    exact Nat.eq_of_mul_eq_mul_left hp h'

theorem exact_of_carryChain (p : ℕ) (U : List ℕ) (C B : ℕ)
    (h : carryChain p C U B) :
    C + layerValue p U = p^U.length * B := by
  induction U generalizing C with
  | nil => simpa [layerValue,carryChain] using h
  | cons u U ih =>
    obtain ⟨c,hc,ht⟩ := h
    have hh := ih c ht
    simp only [layerValue,List.length_cons,pow_succ]
    rw [← Nat.add_assoc,hc,← Nat.mul_add,hh]
    ring

/-- Once nonnegative carry becomes positive it stays positive. -/
theorem carryChain_terminal_positive (p : ℕ) (U : List ℕ) (C B : ℕ)
    (h : carryChain p C U B) (hc : 0 < C) : 0 < B := by
  induction U generalizing C with
  | nil => simp [carryChain] at h; omega
  | cons u U ih =>
    obtain ⟨c,he,ht⟩ := h
    apply ih c ht
    by_contra! hzero
    have : c=0 := by omega
    simp [this] at he
    omega

/-- A maximal layer followed by h empty layers requires its
first contribution to be divisible by the entire power p^(h+1). -/
theorem empty_layer_carry_dvd (p h u B : ℕ) (hp : 0 < p)
    (hc : carryChain p 0 (u :: List.replicate h 0) B) :
    p^(h+1) ∣ u := by
  have hh := exact_of_carryChain p (u :: List.replicate h 0) 0 B hc
  have hzero (n : ℕ) : layerValue p (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,layerValue,ih]
  simp [layerValue,hzero,List.length_replicate] at hh
  exact ⟨B,hh⟩

/-- If positive upper layer u is strictly below the power required
by a run of empty valuation levels, the carry chain is impossible. -/
theorem empty_layer_carry_excluded (p h u B : ℕ) (hp : 0 < p)
    (hu : 0 < u) (hhi : u < p^(h+1)) :
    ¬ carryChain p 0 (u :: List.replicate h 0) B := by
  intro hc
  have hh := empty_layer_carry_dvd p h u B hp hc
  exact (not_le_of_gt hhi) (Nat.le_of_dvd hu hh)
#print axioms empty_layer_carry_dvd
#print axioms empty_layer_carry_excluded
#print axioms carryChain_of_exact
#print axioms exact_of_carryChain
#print axioms carryChain_terminal_positive
end Erdos287
