module
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Arbitrary contact edges with nonnegative weights; at least one
selected endpoint of every edge is needed. Shared endpoints are
charged the weight of each of their incident edges. -/
theorem weighted_contact_capacity (E V : Finset ℕ) (l r : ℕ → ℕ)
    (w : ℕ → ℚ) (S : ℕ → Bool)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hl : ∀ e ∈ E, l e ∈ V)
    (hr : ∀ e ∈ E, r e ∈ V)
    (hc : ∀ e ∈ E, S (l e) = true ∨ S (r e) = true) :
    ∑ e ∈ E, w e ≤
      ∑ d ∈ V, if S d then
        ∑ e ∈ E, ((if d=l e then w e else 0)+(if d=r e then w e else 0))
      else 0 := by
  classical
  let f (d e : ℕ) : ℚ := if S d then
    (if d=l e then w e else 0)+(if d=r e then w e else 0) else 0
  have hsplit (d : ℕ) : (if S d then
        ∑ e ∈ E, ((if d=l e then w e else 0)+(if d=r e then w e else 0))
      else 0) = ∑ e ∈ E, f d e := by
    by_cases h : S d = true <;> simp [f,h]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have hnon : ∀ d ∈ V, 0 ≤ f d e := by
    intro d hd
    dsimp [f]
    split
    · apply add_nonneg
      · split <;> simp [hw e he]
      · split <;> simp [hw e he]
    · exact le_rfl
  rcases hc e he with h | h
  · have hh : w e ≤ f (l e) e := by
      simp [f,h]
      split <;> linarith [hw e he]
    exact hh.trans (Finset.single_le_sum hnon (hl e he))
  · have hh : w e ≤ f (r e) e := by
      simp [f,h]
      split <;> linarith [hw e he]
    exact hh.trans (Finset.single_le_sum hnon (hr e he))

/-- Disjoint row membership lets local upper envelopes be added. -/
theorem contact_capacity_rows (E V P : Finset ℕ)
    (l r row : ℕ → ℕ) (w : ℕ → ℚ) (S : ℕ → Bool) (C : ℕ → ℚ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hl : ∀ e ∈ E, l e ∈ V) (hr : ∀ e ∈ E, r e ∈ V)
    (hc : ∀ e ∈ E, S (l e) = true ∨ S (r e) = true)
    (hrow : ∀ d ∈ V, row d ∈ P)
    (hb : ∀ p ∈ P, (∑ d ∈ V.filter (fun d => row d=p), if S d then
        ∑ e ∈ E, ((if d=l e then w e else 0)+(if d=r e then w e else 0))
      else 0) ≤ C p) :
    ∑ e ∈ E, w e ≤ ∑ p ∈ P, C p := by
  classical
  let f (d : ℕ) : ℚ := if S d then
        ∑ e ∈ E, ((if d=l e then w e else 0)+(if d=r e then w e else 0))
      else 0
  have hbase := weighted_contact_capacity E V l r w S hw hl hr hc
  have hs : ∑ p ∈ P, ∑ d ∈ V.filter (fun d => row d=p), f d = ∑ d ∈ V, f d := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_eq_single (row d)]
    · simp
    · intro p hp hne
      simp [Ne.symm hne]
    · exact fun hn => False.elim (hn (hrow d hd))
  change ∑ e ∈ E, w e ≤ ∑ d ∈ V, f d at hbase
  rw [← hs] at hbase
  exact hbase.trans (Finset.sum_le_sum hb)

/-- A site-disjoint contact set admits an injective selected witness
per edge. Its cardinality cannot exceed the sum of row capacities. -/
theorem disjoint_contact_count (E T : Finset ℕ) (l r : ℕ → ℕ)
    (hc : ∀ e ∈ E, l e ∈ T ∨ r e ∈ T)
    (hd : ∀ e ∈ E, ∀ f ∈ E, e≠f →
      l e≠l f ∧ l e≠r f ∧ r e≠l f ∧ r e≠r f) :
    E.card ≤ T.card := by
  classical
  let g (e : ℕ) := if l e ∈ T then l e else r e
  have hg : ∀ e ∈ E, g e ∈ T := by
    intro e he
    by_cases hh : l e ∈ T
    · simp [g,hh]
    · simpa [g,hh] using (hc e he).resolve_left hh
  have hi : Set.InjOn g E := by
    intro e he f hf heq
    by_contra hne
    obtain ⟨h1,h2,h3,h4⟩ := hd e he f hf hne
    dsimp [g] at heq
    split at heq <;> split at heq <;> contradiction
  exact Finset.card_le_card_of_injOn g hg hi

/-- A pure contact-count certificate cannot produce a strict deficit
when a candidate edge set has at most as many edges as live rows,
each of which has at least one available contact. -/
theorem capacity_no_deficit (P : Finset ℕ) (C : ℕ → ℕ) (N : ℕ)
    (hN : N ≤ P.card) (hC : ∀ p ∈ P, 1 ≤ C p) :
    N ≤ ∑ p ∈ P, C p := by
  have h : (∑ p ∈ P, (1:ℕ)) ≤ ∑ p ∈ P, C p := Finset.sum_le_sum hC
  exact hN.trans (by simpa using h)
/-- A synthetic two-cycle capacity obstruction. These are abstract
row capacities, not claimed prime-row arithmetical capacities. -/
theorem synthetic_bicyclic_capacity_excluded (T : Finset ℕ)
    (h0 : 0 ∈ T ∨ 1 ∈ T) (h1 : 2 ∈ T ∨ 3 ∈ T)
    (h2 : 4 ∈ T ∨ 5 ∈ T) (h3 : 6 ∈ T ∨ 7 ∈ T)
    (hb : T.card ≤ 3) : False := by
  have hh := disjoint_contact_count (Finset.range 4) T (fun i => 2*i) (fun i => 2*i+1)
    (by intro e he; have h : e<4 := Finset.mem_range.mp he; interval_cases e <;> assumption)
    (by intro e he f hf hne; have := Finset.mem_range.mp he; have := Finset.mem_range.mp hf; omega)
  simp at hh
  omega
/-- For a row decomposition with a known price vector, any strict
weighted-capacity deficit is a contradiction. -/
theorem weighted_capacity_excludes (E V P : Finset ℕ)
    (l r row : ℕ → ℕ) (w : ℕ → ℚ) (S : ℕ → Bool) (C : ℕ → ℚ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hl : ∀ e ∈ E, l e ∈ V) (hr : ∀ e ∈ E, r e ∈ V)
    (hc : ∀ e ∈ E, S (l e) = true ∨ S (r e) = true)
    (hrow : ∀ d ∈ V, row d ∈ P)
    (hb : ∀ p ∈ P, (∑ d ∈ V.filter (fun d => row d=p), if S d then
        ∑ e ∈ E, ((if d=l e then w e else 0)+(if d=r e then w e else 0))
      else 0) ≤ C p)
    (hdef : ∑ p ∈ P, C p < ∑ e ∈ E, w e) : False := by
  exact (not_le_of_gt hdef) (contact_capacity_rows E V P l r row w S C hw hl hr hc hrow hb)
/-- If row capacities cover at most one individual selected site but
there are strictly more disjoint contact edges than participating
rows, all choices are incompatible. -/
theorem disjoint_contact_row_deficit (E T P : Finset ℕ) (l r row : ℕ → ℕ) (C : ℕ → ℕ)
    (hc : ∀ e ∈ E, l e ∈ T ∨ r e ∈ T)
    (hd : ∀ e ∈ E, ∀ f ∈ E, e≠f →
      l e≠l f ∧ l e≠r f ∧ r e≠l f ∧ r e≠r f)
    (hr : ∀ x ∈ T, row x ∈ P)
    (hb : ∀ p ∈ P, (T.filter (fun x => row x=p)).card ≤ C p)
    (hdef : ∑ p ∈ P, C p < E.card) :
    False := by
  have hcount := disjoint_contact_count E T l r hc hd
  have hsum : ∑ p ∈ P, (T.filter (fun x => row x=p)).card = T.card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      (∑ x ∈ T, ∑ p ∈ P, if row x=p then (1:ℕ) else 0) =
        ∑ x ∈ T, 1 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_eq_single (row x)]
          · simp
          · intro p hp hne
            simp [Ne.symm hne]
          · exact fun hn => False.elim (hn (hr x hx))
      _ = ∑ x ∈ T, (1:ℕ) := rfl
  have hcap := Finset.sum_le_sum hb
  omega
#print axioms disjoint_contact_row_deficit
#print axioms weighted_capacity_excludes
#print axioms synthetic_bicyclic_capacity_excluded
#print axioms disjoint_contact_count
#print axioms capacity_no_deficit
#print axioms weighted_contact_capacity
#print axioms contact_capacity_rows
end Erdos287
