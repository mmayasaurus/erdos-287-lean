import Mathlib.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Basic

namespace CompactWideRecurrence

def normalizedBin (p n : ℕ) : ℕ := (100 * 2^n) / p^(Nat.log p (2^n))

theorem bin_bounds {p n : ℕ} (hp : 1 < p) :
    100 ≤ normalizedBin p n ∧ normalizedBin p n < 100*p := by
  have hpos : 0 < p^(Nat.log p (2^n)) := pow_pos (by omega) _
  have hlo := Nat.pow_log_le_self p (x := 2^n) (by positivity)
  have hhi := Nat.lt_pow_succ_log_self hp (2^n)
  rw [Nat.succ_eq_add_one, pow_add, pow_one] at hhi
  unfold normalizedBin
  constructor
  · exact (Nat.le_div_iff_mul_le hpos).2 (Nat.mul_le_mul_left _ hlo)
  · exact (Nat.div_lt_iff_lt_mul hpos).2 (by nlinarith)

theorem recurrence_indices {ι : Type*} [Finite ι] (p : ι → ℕ)
    (hp : ∀ i, 1 < p i) (L : ℕ) (hP : ∀ i, p i ≤ L) (K : ℕ) :
    ∃ n m : ℕ, n+K < m ∧ ∀ i, normalizedBin (p i) n = normalizedBin (p i) m := by
  let f : ℕ → (ι → Fin (100*L)) := fun n i =>
    ⟨normalizedBin (p i) n, lt_of_lt_of_le (bin_bounds (n:=n) (hp i)).2 (by have := hP i; omega)⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hy' : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨n, hn, _⟩ := hy'.exists_gt 0
  obtain ⟨m, hm, hnm⟩ := hy'.exists_gt (n+K)
  refine ⟨n,m,hnm,?_⟩
  intro i
  have hfn : f n = y := hn
  have hfm : f m = y := hm
  exact congrArg (fun g : ι → Fin (100*L) => (g i).val) (hfn.trans hfm.symm)

theorem recurrence_ratio {p n m : ℕ} (hp : 1 < p) (hnm : n ≤ m)
    (hbin : normalizedBin p n = normalizedBin p m) :
    100*p^(Nat.log p (2^m)-Nat.log p (2^n)) < 101*2^(m-n) ∧
    100*2^(m-n) < 101*p^(Nat.log p (2^m)-Nat.log p (2^n)) := by
  let a := Nat.log p (2^n)
  let b := Nat.log p (2^m)
  let t := normalizedBin p n
  have hab : a ≤ b := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hnm)
  have hpa : 0 < p^a := pow_pos (by omega) _
  have hpb : 0 < p^b := pow_pos (by omega) _
  have ht : 100 ≤ t := (bin_bounds (n:=n) hp).1
  have hna : t*p^a ≤ 100*2^n := (Nat.le_div_iff_mul_le hpa).1 (by rfl)
  have hnb : 100*2^n < (t+1)*p^a := (Nat.div_lt_iff_lt_mul hpa).1 (by change t<t+1; omega)
  have hma : t*p^b ≤ 100*2^m := (Nat.le_div_iff_mul_le hpb).1 (by change t ≤ normalizedBin p m; rw [← hbin])
  have hmb : 100*2^m < (t+1)*p^b := (Nat.div_lt_iff_lt_mul hpb).1 (by change normalizedBin p m < t+1; rw [← hbin]; omega)
  have hpowp : p^b = p^a*p^(b-a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  have hpow2 : 2^m = 2^n*2^(m-n) := by rw [← pow_add, Nat.add_sub_of_le hnm]
  rw [hpowp, hpow2] at hma hmb
  have h1 : t*p^(b-a) < (t+1)*2^(m-n) := by
    have h := Nat.mul_le_mul_right (2^(m-n)) hnb.le
    have h' := Nat.mul_lt_mul_of_pos_right hnb (show 0 < 2^(m-n) by positivity)
    have hh : p^a*(t*p^(b-a)) < p^a*((t+1)*2^(m-n)) := by nlinarith
    exact (Nat.mul_lt_mul_left hpa).1 hh
  have h2 : t*2^(m-n) < (t+1)*p^(b-a) := by
    have h' := Nat.mul_le_mul_right (2^(m-n)) hna
    have hh : p^a*(t*2^(m-n)) < p^a*((t+1)*p^(b-a)) := by nlinarith
    exact (Nat.mul_lt_mul_left hpa).1 hh
  change 100*p^(b-a) < 101*2^(m-n) ∧ 100*2^(m-n) < 101*p^(b-a)
  constructor
  · by_contra! hf
    have hz : 2^(m-n) ≤ p^(b-a) := by omega
    have hh := Nat.mul_le_mul_left (t-100) hz
    have he : t = 100+(t-100) := by omega
    nlinarith
  · by_contra! hf
    have hz : p^(b-a) ≤ 2^(m-n) := by omega
    have hh := Nat.mul_le_mul_left (t-100) hz
    have he : t = 100+(t-100) := by omega
    nlinarith

#print axioms recurrence_indices
#print axioms recurrence_ratio
end CompactWideRecurrence
