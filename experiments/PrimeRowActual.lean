module
public import PrimeRowFlow
public import Window
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- The numerator of a prime row is forced to vanish modulo p by an
exact integer sum, when p occurs to first power in each denominator
of the row. A coprime cleared denominator B is supplied explicitly. -/
theorem prime_row_clear_exact (p : ℕ) [Fact p.Prime]
    (T : Finset ℕ) (d k : ℕ → ℕ) (L B C : ℕ)
    (hL : L = p * B) (hB : (B : ZMod p) ≠ 0)
    (hd : ∀ i ∈ T, d i * k i = L)
    (hs : ∑ i ∈ T, k i = L * C)
    (hco : ∀ i ∈ T, p ∣ d i → ((d i / p : ℕ) : ZMod p) ≠ 0) :
    ∑ i ∈ T.filter (fun i => p ∣ d i),
      (1 : ZMod p) / (d i / p : ℕ) = 0 := by
  classical
  have hzero : (∑ i ∈ T, (k i : ZMod p)) = 0 := by
    rw [← Nat.cast_sum, hs, hL]
    push_cast
    simp
  have hrow (i : ℕ) (hi : i ∈ T) :
      (k i : ZMod p) = if p ∣ d i then (B : ZMod p) / (d i / p : ℕ) else 0 := by
    by_cases hh : p ∣ d i
    · rw [if_pos hh]
      obtain ⟨c,hc⟩ := hh
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      have hdp : d i / p = c := by rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
      have he : c * k i = B := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
        rw [← Nat.mul_assoc, ← hc, hd i hi, hL]
      apply (eq_div_iff (hco i hi (Dvd.intro c hc.symm))).2
      rw [hdp]
      have hh := congrArg (fun n : ℕ => (n : ZMod p)) he
      push_cast at hh
      simpa [mul_comm] using hh
    · rw [if_neg hh]
      have hcast : (d i : ZMod p) ≠ 0 := by
        simpa [ZMod.natCast_eq_zero_iff] using hh
      have h := congrArg (fun n : ℕ => (n : ZMod p)) (hd i hi)
      rw [hL] at h
      push_cast at h
      simp at h
      exact h.resolve_left hcast
  have hs' : ∑ i ∈ T, (k i : ZMod p) =
      ∑ i ∈ T, if p ∣ d i then (B : ZMod p) / (d i / p : ℕ) else 0 :=
    Finset.sum_congr rfl hrow
  rw [hs', ← Finset.sum_filter] at hzero
  have hh : (B : ZMod p) * ∑ i ∈ T.filter (fun i => p ∣ d i),
      (1 : ZMod p) / (d i / p : ℕ) = 0 := by
    rw [Finset.mul_sum]
    simpa [div_eq_mul_inv] using hzero
  exact (mul_eq_zero.mp hh).resolve_left hB
theorem prime_row_graph_neighbor_balance (P : Finset ℕ) (w : ℕ → ℕ → ℤ) (a A : ℕ → ℤ)
    (z : ℕ → ℕ → ℤ)
    (hs : ∀ p q, w p q = w q p) (hd : ∀ p, w p p = 0)
    (hp : ∀ p ∈ P, p.Prime)
    (hA : ∀ p ∈ P, A p ≠ 0)
    (hq : ∀ p ∈ P, ∀ q ∈ (P.erase p).filter (fun q => w p q ≠ 0), (q : ZMod p) ≠ 0)
    (hz : ∀ p ∈ P, ∀ q ∈ (P.erase p).filter (fun q => w p q ≠ 0), z p q * ((q : ℤ) - p) = A p)
    (hr : ∀ (p) (h : p ∈ P), letI : Fact p.Prime := ⟨hp p h⟩
      (a p : ZMod p) + ∑ q ∈ (P.erase p).filter (fun q => w p q ≠ 0), (w p q : ZMod p) / (q : ZMod p) = 0)
    (hb : ∀ p ∈ P, (a p * A p + ∑ q ∈ (P.erase p).filter (fun q => w p q ≠ 0), w p q * z p q).natAbs < p) :
    ∑ p ∈ P, ∑ q ∈ P, (w p q : ℚ) = 2 * ∑ p ∈ P, (p : ℚ) * (a p : ℚ) := by
  classical
  let N p := a p * A p + ∑ q ∈ (P.erase p).filter (fun q => w p q ≠ 0), w p q * z p q
  apply prime_row_modular_balance P (fun p q => (w p q : ℚ)) (fun p => (a p : ℚ)) N A
  · intro p q
    exact_mod_cast hs p q
  · intro p
    exact_mod_cast hd p
  · exact hA
  · intro p h
    letI : Fact p.Prime := ⟨hp p h⟩
    exact prime_row_difference_dvd p ((P.erase p).filter (fun q => w p q ≠ 0)) (w p) (a p) (A p) (z p) (hq p h) (hz p h) (hr p h)
  · exact hb
  · intro p h
    dsimp [N]
    push_cast
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ q ∈ P, (A p : ℚ) * ((w p q : ℚ) / ((q : ℚ) - p)) =
      ∑ q ∈ (P.erase p).filter (fun q => w p q ≠ 0), (A p : ℚ) * ((w p q : ℚ) / ((q : ℚ) - p)) := by
      rw [Finset.sum_filter]
      rw [← Finset.sum_erase_add _ _ h]
      simp only [sub_self, div_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hh : w p q = 0 <;> simp [hh]
    rw [hsum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro q hq'
      have hne : (q : ℚ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp (Finset.mem_filter.mp hq').1).1)
      have hh : (z p q : ℚ) * ((q : ℚ) - p) = (A p : ℚ) := by exact_mod_cast hz p h q hq'
      rw [← hh]
      field_simp

/-- For a positive row, a positive integer numerator below its prime
cannot vanish modulo that prime. This applies to the minimum prime of
a closed component, where all neighbor differences are positive. -/
theorem prime_row_positive_numerator (p : ℕ) [Fact p.Prime]
    (Q : Finset ℕ) (w : ℕ → ℤ) (a A : ℤ) (z : ℕ → ℤ)
    (hq : ∀ q ∈ Q, (q : ZMod p) ≠ 0)
    (hz : ∀ q ∈ Q, z q * ((q : ℤ) - p) = A)
    (hlo : 0 < a * A + ∑ q ∈ Q, w q * z q)
    (hhi : a * A + ∑ q ∈ Q, w q * z q < p) :
    (a : ZMod p) + ∑ q ∈ Q, (w q : ZMod p) / (q : ZMod p) ≠ 0 := by
  intro hr
  have hd := prime_row_difference_dvd p Q w a A z hq hz hr
  have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (le_of_lt hlo) hhi hd
  omega

/-- Actual row exclusion: choose alternative integer cofactors t whose
residues agree with d/p and clear them with A. If the resulting positive
numerator is below p, the original exact sum is impossible. This
allows neighbor differences and singleton cofactors in the same row. -/
theorem prime_row_integer_reconstruction (p : ℕ) [Fact p.Prime]
    (T : Finset ℕ) (d k : ℕ → ℕ) (L B C : ℕ)
    (t z : ℕ → ℤ) (A : ℤ)
    (hL : L = p * B) (hB : (B : ZMod p) ≠ 0)
    (hd : ∀ i ∈ T, d i * k i = L)
    (hs : ∑ i ∈ T, k i = L * C)
    (hco : ∀ i ∈ T, p ∣ d i → ((d i / p : ℕ) : ZMod p) ≠ 0)
    (ht : ∀ i ∈ T, p ∣ d i → (t i : ZMod p) = ((d i / p : ℕ) : ZMod p))
    (hz : ∀ i ∈ T, p ∣ d i → z i * t i = A)
    (hlo : 0 < ∑ i ∈ T.filter (fun i => p ∣ d i), z i)
    (hhi : ∑ i ∈ T.filter (fun i => p ∣ d i), z i < p) : False := by
  classical
  have hr := prime_row_clear_exact p T d k L B C hL hB hd hs hco
  let R := T.filter (fun i => p ∣ d i)
  have hrow : ∀ i ∈ R, (z i : ZMod p) = (A : ZMod p) / (d i / p : ℕ) := by
    intro i hi
    have ⟨hi',hp'⟩ := Finset.mem_filter.mp hi
    apply (eq_div_iff (hco i hi' hp')).2
    have hh := congrArg (fun n : ℤ => (n : ZMod p)) (hz i hi' hp')
    push_cast at hh
    rwa [ht i hi' hp'] at hh
  have hzsum : (∑ i ∈ R, (z i : ZMod p)) = 0 := by
    calc
      _ = ∑ i ∈ R, (A : ZMod p) / (d i / p : ℕ) := Finset.sum_congr rfl hrow
      _ = (A : ZMod p) * ∑ i ∈ R, (1 : ZMod p) / (d i / p : ℕ) := by
        rw [Finset.mul_sum]
        simp [div_eq_mul_inv]
      _ = 0 := by rw [show ∑ i ∈ R, (1 : ZMod p) / (d i / p : ℕ) = 0 from hr, mul_zero]
  have hdiv : (p : ℤ) ∣ ∑ i ∈ R, z i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hzsum
  have hN := Int.eq_zero_of_dvd_of_nonneg_of_lt (le_of_lt hlo) hhi hdiv
  exact (ne_of_gt hlo) hN

/-- Three prime-pair denominators exhibit a locally compatible row
but no nonempty globally integer reciprocal sum. -/
theorem prime_triangle_fixture :
    ((113 + 101 : ℕ) % 107 = 0) ∧
    (([113,107,101] : List ℕ).sublists.all (fun xs =>
      xs.isEmpty || xs.sum % 1221191 != 0)) = true := by decide +kernel

#print axioms prime_row_integer_reconstruction
#print axioms prime_row_positive_numerator
#print axioms prime_triangle_fixture
#print axioms prime_row_graph_neighbor_balance
#print axioms prime_row_clear_exact
end Erdos287
