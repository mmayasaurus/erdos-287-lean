import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
import SparseResidueMenu
open scoped BigOperators
namespace ParityLiftBarrier

/-- Two integers in a short interval with the same residue are equal. -/
theorem short_lift_unique (a b L U p : ℤ)
    (ha : L≤a ∧ a≤U) (hb : L≤b ∧ b≤U)
    (hp : U-L<p) (h : a%p=b%p) : a=b := by
  have hd : p ∣ b-a := Int.modEq_iff_dvd.mp h
  obtain ⟨k,hk⟩ := hd
  have hpp : 0<p := by omega
  by_cases hz : k=0
  · rw [hz,mul_zero] at hk
    omega
  · rcases lt_or_gt_of_ne hz with hn|hn
    · have hle : p*k≤p*(-1) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hpp)
      omega
    · have hle : p*1≤p*k := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hpp)
      omega

/-- An exact lifted signed weighted row yields a parity relation
using just the odd weights. -/
theorem parity_of_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι→ℕ) (x : ι→Bool) (t : ℕ)
    (h : (∑ i,if x i then w i else 0)=t) :
    (∑ i∈Finset.univ.filter (fun i=>w i%2=1),if x i then 1 else 0)%2=t%2 := by
  have h2 := congrArg (fun n:ℕ=>n%2) h
  rw [SparseResidueMenu.row_zero_filter w 2 x] at h2
  rw [←h2]
  have hs : (Finset.univ.filter fun i=>w i%2≠0) =
      (Finset.univ.filter fun i=>w i%2=1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hh := (Finset.mem_filter.mp hi).2
  rw [hh]

/-- Two distinct primes whose product exceeds M cannot divide the same
positive even carrier. -/
theorem large_prime_carrier_unique (M n p q : ℕ)
    (hpos : 0<n) (hn : n≤M) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hbig : M<p*q) (hpn : p∣n) (hqn : q∣n) : False := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hd := hc.mul_dvd_of_dvd_of_dvd hpn hqn
  have hh := Nat.le_of_dvd hpos hd
  omega

#print axioms parity_of_lift
#print axioms short_lift_unique
#print axioms large_prime_carrier_unique
end ParityLiftBarrier
