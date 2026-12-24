module
public import Mathlib.Tactic
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- A symmetric weighted prime incidence graph, viewed as a signed reciprocal flow. -/
theorem prime_row_flow_balance (P : Finset ℕ) (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hr : ∀ p ∈ P, a p + ∑ q ∈ P, w p q / ((q : ℚ) - p) = 0) :
    ∑ p ∈ P, ∑ q ∈ P, w p q = 2 * ∑ p ∈ P, (p : ℚ) * a p := by
  classical
  let f (p q : ℕ) : ℚ := (p : ℚ) * (w p q / ((q : ℚ) - p))
  have hpair (p q : ℕ) : f p q + f q p = -w p q := by
    by_cases h : p = q
    · subst q
      simp [f, hd]
    · have hq : (q : ℚ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
      have hp : (p : ℚ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      dsimp [f]
      rw [← hs p q]
      field_simp
      <;> ring
  have hrow (p : ℕ) (hp : p ∈ P) : ∑ q ∈ P, f p q = -(p : ℚ) * a p := by
    simp only [f, ← Finset.mul_sum]
    have h := hr p hp
    have h' : ∑ q ∈ P, w p q / ((q : ℚ) - p) = -a p := by linarith
    rw [h']
    ring
  have hswap : ∑ p ∈ P, ∑ q ∈ P, f q p = ∑ p ∈ P, ∑ q ∈ P, f p q :=
    Finset.sum_comm
  have htot : (∑ p ∈ P, ∑ q ∈ P, f p q) + (∑ p ∈ P, ∑ q ∈ P, f q p) =
      -(∑ p ∈ P, ∑ q ∈ P, w p q) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_neg_distrib]
  have hsum : ∑ p ∈ P, ∑ q ∈ P, f p q = -(∑ p ∈ P, (p : ℚ) * a p) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hrow p hp]
    ring
  rw [hswap, hsum] at htot
  linarith

/-- A nonempty component with no singleton contribution cannot have all rows
reconstruct to exact rational zero. -/
theorem prime_row_flow_nonzero (P : Finset ℕ) (w : ℕ → ℕ → ℚ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hpos : 0 < ∑ p ∈ P, ∑ q ∈ P, w p q) :
    ∃ p ∈ P, ∑ q ∈ P, w p q / ((q : ℚ) - p) ≠ 0 := by
  by_contra! h
  have hb := prime_row_flow_balance P w (fun _ => 0) hs hd (by simpa using h)
  simp at hb
  linarith
/-- A bounded modular numerator reconstructs to an exact rational row. -/
theorem prime_row_small_numerator (p : ℕ) (N A : ℤ) (r : ℚ)
    (hA : A ≠ 0) (hd : (p : ℤ) ∣ N) (hb : N.natAbs < p)
    (he : (N : ℚ) = (A : ℚ) * r) : r = 0 := by
  have hN : N = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hb)
  rw [hN, Int.cast_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hA)

/-- If every row's numerator is small enough, the modular tests force
the global balance relation. -/
theorem prime_row_modular_balance (P : Finset ℕ) (w : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (N A : ℕ → ℤ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hA : ∀ p ∈ P, A p ≠ 0)
    (hm : ∀ p ∈ P, (p : ℤ) ∣ N p)
    (hb : ∀ p ∈ P, (N p).natAbs < p)
    (he : ∀ p ∈ P, (N p : ℚ) = (A p : ℚ) *
      (a p + ∑ q ∈ P, w p q / ((q : ℚ) - p))) :
    ∑ p ∈ P, ∑ q ∈ P, w p q = 2 * ∑ p ∈ P, (p : ℚ) * a p := by
  apply prime_row_flow_balance P w a hs hd
  intro p hp
  exact prime_row_small_numerator p (N p) (A p) _ (hA p hp) (hm p hp) (hb p hp) (he p hp)
/-- Replace a modular prime-row reciprocal by the signed difference
denominator q-p, and clear it using integer multipliers. -/
theorem prime_row_difference_dvd (p : ℕ) (Q : Finset ℕ) (w : ℕ → ℤ)
    (a A : ℤ) (z : ℕ → ℤ) [hp : Fact p.Prime]
    (hq : ∀ q ∈ Q, (q : ZMod p) ≠ 0)
    (hz : ∀ q ∈ Q, z q * ((q : ℤ) - p) = A)
    (hr : (a : ZMod p) + ∑ q ∈ Q, (w q : ZMod p) / (q : ZMod p) = 0) :
    (p : ℤ) ∣ a * A + ∑ q ∈ Q, w q * z q := by
  letI : Fact p.Prime := hp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have hmul : ∀ q ∈ Q, (z q : ZMod p) = (A : ZMod p) / (q : ZMod p) := by
    intro q hq'
    apply (eq_div_iff (hq q hq')).2
    have h := congrArg (fun t : ℤ => (t : ZMod p)) (hz q hq')
    push_cast at h
    simpa using h
  have hsum : ∑ q ∈ Q, (w q : ZMod p) * (z q : ZMod p) =
      (A : ZMod p) * ∑ q ∈ Q, (w q : ZMod p) / (q : ZMod p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq'
    rw [hmul q hq']
    ring
  rw [hsum]
  have h := congrArg (fun x : ZMod p => (A : ZMod p) * x) hr
  rw [mul_add, mul_zero] at h
  simpa [mul_comm] using h
/-- Combining the exact graph identity with prime-row congruences.
The local numerator bounds are independent hypotheses, not automatic
consequences of primality. -/
theorem prime_row_graph_balance (P : Finset ℕ) (w : ℕ → ℕ → ℤ) (a A : ℕ → ℤ)
    (z : ℕ → ℕ → ℤ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hp : ∀ p ∈ P, p.Prime)
    (hA : ∀ p ∈ P, A p ≠ 0)
    (hq : ∀ p ∈ P, ∀ q ∈ P.erase p, (q : ZMod p) ≠ 0)
    (hz : ∀ p ∈ P, ∀ q ∈ P.erase p, z p q * ((q : ℤ) - p) = A p)
    (hr : ∀ (p) (h : p ∈ P), letI : Fact p.Prime := ⟨hp p h⟩
      (a p : ZMod p) + ∑ q ∈ P.erase p, (w p q : ZMod p) / (q : ZMod p) = 0)
    (hb : ∀ p ∈ P, (a p * A p + ∑ q ∈ P.erase p, w p q * z p q).natAbs < p) :
    ∑ p ∈ P, ∑ q ∈ P, (w p q : ℚ) = 2 * ∑ p ∈ P, (p : ℚ) * (a p : ℚ) := by
  classical
  let N p := a p * A p + ∑ q ∈ P.erase p, w p q * z p q
  apply prime_row_modular_balance P (fun p q => (w p q : ℚ)) (fun p => (a p : ℚ)) N A
  · intro p q
    exact_mod_cast hs p q
  · intro p
    exact_mod_cast hd p
  · exact hA
  · intro p h
    letI : Fact p.Prime := ⟨hp p h⟩
    exact prime_row_difference_dvd p (P.erase p) (w p) (a p) (A p) (z p) (hq p h) (hz p h) (hr p h)
  · exact hb
  · intro p h
    dsimp [N]
    push_cast
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ q ∈ P, (A p : ℚ) * ((w p q : ℚ) / ((q : ℚ) - p)) =
      ∑ q ∈ P.erase p, (A p : ℚ) * ((w p q : ℚ) / ((q : ℚ) - p)) := by
      rw [← Finset.sum_erase_add _ _ h]
      simp
    rw [hsum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro q hq'
      have hne : (q : ℚ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hq').1)
      have hh : (z p q : ℚ) * ((q : ℚ) - p) = (A p : ℚ) := by exact_mod_cast hz p h q hq'
      rw [← hh]
      field_simp
/-- In a nonempty closed component with no singleton terms, at least
one row must fail the small-numerator criterion. -/
theorem prime_row_graph_large_numerator (P : Finset ℕ) (w : ℕ → ℕ → ℤ) (A : ℕ → ℤ)
    (z : ℕ → ℕ → ℤ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hp : ∀ p ∈ P, p.Prime)
    (hA : ∀ p ∈ P, A p ≠ 0)
    (hq : ∀ p ∈ P, ∀ q ∈ P.erase p, (q : ZMod p) ≠ 0)
    (hz : ∀ p ∈ P, ∀ q ∈ P.erase p, z p q * ((q : ℤ) - p) = A p)
    (hr : ∀ (p) (h : p ∈ P), letI : Fact p.Prime := ⟨hp p h⟩
      ∑ q ∈ P.erase p, (w p q : ZMod p) / (q : ZMod p) = 0)
    (hw : 0 < ∑ p ∈ P, ∑ q ∈ P, (w p q : ℚ)) :
    ∃ p ∈ P, p ≤ (∑ q ∈ P.erase p, w p q * z p q).natAbs := by
  by_contra! h
  have hb := prime_row_graph_balance P w (fun _ => 0) A z hs hd hp hA hq hz
    (by intro p hp'; simpa using hr p hp') (by simpa using h)
  simp at hb
  linarith
#print axioms prime_row_graph_large_numerator
#print axioms prime_row_graph_balance
#print axioms prime_row_difference_dvd
#print axioms prime_row_modular_balance
#print axioms prime_row_flow_balance
#print axioms prime_row_flow_nonzero
end Erdos287
