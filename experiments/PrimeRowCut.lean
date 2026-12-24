module
public import PrimeRowNormalized
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Internal rational flows cancel over any finite vertex set. -/
theorem internal_flow_zero (U : Finset ℕ) (x : ℕ → ℚ) (w : ℕ → ℕ → ℚ)
    (hs : ∀ p q, w p q = w q p) :
    ∑ p ∈ U, ∑ q ∈ U, w p q / (x q-x p) = 0 := by
  let f (p q : ℕ) := w p q / (x q-x p)
  have hneg (p q : ℕ) : f q p = - f p q := by
    dsimp [f]
    rw [← hs p q, ← neg_sub (x q) (x p), div_neg]
  have hswap : (∑ p ∈ U, ∑ q ∈ U, f q p) = ∑ p ∈ U, ∑ q ∈ U, f p q :=
    Finset.sum_comm
  have hrev : (∑ p ∈ U, ∑ q ∈ U, f q p) =
      -(∑ p ∈ U, ∑ q ∈ U, f p q) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun q hq => hneg p q)
  rw [hrev] at hswap
  change ∑ p ∈ U, ∑ q ∈ U, f p q = 0
  linarith

/-- Only rows in U need reconstruct; crossing edges must balance the
singleton weights in U after all internal edges cancel. -/
theorem rational_cut_balance (P U : Finset ℕ) (x : ℕ → ℚ)
    (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (hU : U ⊆ P) (hs : ∀ p q, w p q = w q p)
    (hr : ∀ p ∈ U, a p + ∑ q ∈ P, w p q / (x q-x p) = 0) :
    (∑ p ∈ U, a p) + ∑ p ∈ U, ∑ q ∈ P \ U, w p q / (x q-x p) = 0 := by
  classical
  have hsplit (p : ℕ) :
      ∑ q ∈ P, w p q / (x q-x p) =
      (∑ q ∈ U, w p q / (x q-x p)) +
        ∑ q ∈ P \ U, w p q / (x q-x p) := by
    rw [← Finset.sum_sdiff hU]
    ring
  have hsum : ∑ p ∈ U, (a p + ∑ q ∈ P, w p q / (x q-x p)) = 0 := by
    apply Finset.sum_eq_zero
    exact hr
  simp_rw [hsplit, Finset.sum_add_distrib] at hsum
  rw [internal_flow_zero U x w hs, zero_add] at hsum
  exact hsum

/-- A reconstructed lower cut with a positive crossing edge is impossible. -/
theorem rational_lower_cut_excluded (P U : Finset ℕ) (x : ℕ → ℚ)
    (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (hU : U ⊆ P) (hs : ∀ p q, w p q = w q p)
    (hr : ∀ p ∈ U, a p + ∑ q ∈ P, w p q / (x q-x p) = 0)
    (ha : ∀ p ∈ U, 0 ≤ a p)
    (hw : ∀ p ∈ U, ∀ q ∈ P \ U, 0 ≤ w p q)
    (hx : ∀ p ∈ U, ∀ q ∈ P \ U, w p q ≠ 0 → x p < x q)
    (hpos : ∃ p ∈ U, ∃ q ∈ P \ U, 0 < w p q) : False := by
  classical
  have hnon (p : ℕ) (hp : p ∈ U) (q : ℕ) (hq : q ∈ P \ U) :
      0 ≤ w p q / (x q-x p) := by
    by_cases h : w p q = 0
    · simp [h]
    · exact div_nonneg (hw p hp q hq) (sub_nonneg.mpr (hx p hp q hq h).le)
  obtain ⟨p,hp,q,hq,hpq⟩ := hpos
  have hqpos : 0 < w p q / (x q-x p) :=
    div_pos hpq (sub_pos.mpr (hx p hp q hq (ne_of_gt hpq)))
  have hsub : 0 < ∑ t ∈ P \ U, w p t / (x t-x p) :=
    Finset.sum_pos' (hnon p hp) ⟨q,hq,hqpos⟩
  have hbig : 0 < ∑ t ∈ U, ∑ q ∈ P \ U, w t q / (x q-x t) :=
    Finset.sum_pos' (fun t ht => Finset.sum_nonneg (hnon t ht)) ⟨p,hp,hsub⟩
  have hh := rational_cut_balance P U x w a hU hs hr
  have hpa := Finset.sum_nonneg ha
  linarith

/-- Same obstruction if the cut contains a positive singleton. -/
theorem rational_lower_cut_singleton_excluded (P U : Finset ℕ) (x : ℕ → ℚ)
    (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (hU : U ⊆ P) (hs : ∀ p q, w p q = w q p)
    (hr : ∀ p ∈ U, a p + ∑ q ∈ P, w p q / (x q-x p) = 0)
    (ha : ∀ p ∈ U, 0 ≤ a p)
    (hw : ∀ p ∈ U, ∀ q ∈ P \ U, 0 ≤ w p q)
    (hx : ∀ p ∈ U, ∀ q ∈ P \ U, w p q ≠ 0 → x p < x q)
    (hpos : ∃ p ∈ U, 0 < a p) : False := by
  have hnon : 0 ≤ ∑ p ∈ U, ∑ q ∈ P \ U, w p q / (x q-x p) := by
    apply Finset.sum_nonneg
    intro p hp
    apply Finset.sum_nonneg
    intro q hq
    by_cases h : w p q = 0
    · simp [h]
    · exact div_nonneg (hw p hp q hq) (sub_nonneg.mpr (hx p hp q hq h).le)
  have hpa := Finset.sum_pos' ha hpos
  have hh := rational_cut_balance P U x w a hU hs hr
  linarith
/-- Cross-band normalized candidate row: all positive transformed
cofactors have total numerator below 101, so all nonempty subsets
are excluded. This example includes a singleton cofactor. -/
theorem normalized_peeling_fixture :
    ([36,4,9] : List ℕ).sublists.all (fun xs => xs.isEmpty || (xs.sum % 101 != 0)) = true ∧
    (36+4+9 : ℕ) = 49 ∧ 49 < 101 := by decide +kernel
/-- The direct local arithmetic condition for an entire candidate row:
all selected weights are positive and their total is below p. -/
theorem positive_candidate_row_empty (p : ℕ) [Fact p.Prime]
    (P T : Finset ℕ) (c : ℕ → ℕ) (t z : ℕ → ℤ) (A : ℤ) (s : ZMod p)
    (hT : T ⊆ P) (hs : s ≠ 0)
    (hc : ∀ q ∈ P, (c q : ZMod p) ≠ 0)
    (ht : ∀ q ∈ P, (t q : ZMod p) = s * (c q : ZMod p))
    (hz : ∀ q ∈ P, z q * t q = A)
    (hpos : ∀ q ∈ P, 0 < z q)
    (hsmall : ∑ q ∈ P, z q < p)
    (hr : ∑ q ∈ T, (1 : ZMod p) / (c q : ZMod p) = 0) :
    T = ∅ := by
  classical
  by_contra h
  have hn : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have hlo : 0 < ∑ q ∈ T, z q :=
    Finset.sum_pos (fun q hq => hpos q (hT hq)) hn
  have hhi : ∑ q ∈ T, z q < p :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hT (fun q hq _ => (hpos q hq).le)) hsmall
  have hd := scaled_cofactor_modular p T c t z A s hs
    (fun q hq => hc q (hT hq)) (fun q hq => ht q (hT hq))
    (fun q hq => hz q (hT hq)) hr
  have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt (le_of_lt hlo) hhi hd
  omega
#print axioms positive_candidate_row_empty
#print axioms normalized_peeling_fixture
#print axioms internal_flow_zero
#print axioms rational_cut_balance
#print axioms rational_lower_cut_excluded
#print axioms rational_lower_cut_singleton_excluded
end Erdos287
