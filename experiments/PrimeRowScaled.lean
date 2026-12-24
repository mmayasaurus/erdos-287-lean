module
public import PrimeRowActual
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Scaling all modular inverse weights by a nonzero field element and
choosing signed integer representatives preserves exact row cancellation
when the total possible absolute weight is smaller than the modulus. -/
theorem scaled_signed_row_exact (p : ℕ) [Fact p.Prime]
    (T : Finset ℕ) (c : ℕ → ℕ) (v : ℕ → ℤ) (s : ZMod p)
    (hs : s ≠ 0) (hv : ∀ i ∈ T, (v i : ZMod p) = s / (c i : ZMod p))
    (hb : (∑ i ∈ T, (v i).natAbs) < p) :
    (∑ i ∈ T, (1 : ZMod p) / (c i : ZMod p)) = 0 ↔
      ∑ i ∈ T, v i = 0 := by
  classical
  have he : (∑ i ∈ T, (v i : ZMod p)) =
      s * ∑ i ∈ T, (1 : ZMod p) / (c i : ZMod p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hv i hi]
    simp [div_eq_mul_inv]
  constructor
  · intro h
    have hzero : (∑ i ∈ T, (v i : ZMod p)) = 0 := by rw [he, h, mul_zero]
    have hd : (p : ℤ) ∣ ∑ i ∈ T, v i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact hzero
    have habs (U : Finset ℕ) : (∑ i ∈ U, v i).natAbs ≤ ∑ i ∈ U, (v i).natAbs := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simp; have := habs T; omega)
  · intro h
    have hz : (∑ i ∈ T, (v i : ZMod p)) = 0 := by
      rw [← Int.cast_sum, h, Int.cast_zero]
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs

/-- An interval containing no divisible integer excludes any row with
a scaled representative numerator in that interval. -/
theorem scaled_signed_interval_excludes (p : ℕ) [Fact p.Prime]
    (T : Finset ℕ) (c : ℕ → ℕ) (v : ℕ → ℤ) (s : ZMod p)
    (hv : ∀ i ∈ T, (v i : ZMod p) = s / (c i : ZMod p))
    (L H K : ℤ)
    (hlo : L ≤ ∑ i ∈ T, v i) (hhi : ∑ i ∈ T, v i ≤ H)
    (hL : K * p < L) (hH : H < (K+1) * p) :
    (∑ i ∈ T, (1 : ZMod p) / (c i : ZMod p)) ≠ 0 := by
  intro h
  have hz : (∑ i ∈ T, (v i : ZMod p)) = 0 := by
    calc
      _ = s * ∑ i ∈ T, (1 : ZMod p) / (c i : ZMod p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hv i hi]
        simp [div_eq_mul_inv]
      _ = 0 := by rw [h, mul_zero]
  have hd : (p : ℤ) ∣ ∑ i ∈ T, v i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hz
  obtain ⟨z,hz⟩ := hd
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hz] at hlo hhi
  by_cases hzk : z ≤ K
  · have hh := mul_le_mul_of_nonneg_left hzk hp.le
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left (show K+1 ≤ z by omega) hp.le
    nlinarith

#print axioms scaled_signed_row_exact
#print axioms scaled_signed_interval_excludes
end Erdos287
