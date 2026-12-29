import CompactWideRecurrence
import CompactExpandedBandRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
open CompactWideRecurrence

theorem bounded_aligned_endpoints (N : ℕ) :
    ∃ B : ℕ, ∃ e : ℕ → ℕ, N < B ∧ 2 ≤ B ∧ 20∣B ∧
      (∀ p∈evenBasePrimes,90*p^(e p+1)<100*B) ∧
      (∀ p∈evenBasePrimes,0<e p) ∧
      (∀ p∈evenBasePrimes,p^(e p)≤B) ∧
      (∀ p∈evenBasePrimes,B<p^(e p+1)) := by
  let ι := {p : ℕ // p ∈ evenBasePrimes}
  let p : ι → ℕ := Subtype.val
  have hp : ∀ i, 1 < p i := fun i => (evenBasePrime _ i.property).one_lt
  have hpmax : ∀ i, p i ≤ 113 := by
    intro i
    have h := i.property
    change i.val ≤ 113
    simp [evenBasePrimes] at h
    omega
  obtain ⟨n,m,hnm,hbin⟩ := recurrence_indices p hp 113 hpmax (N+20)
  let d := m-n
  let B := 15*2^(d-4)
  let j (q : ℕ) := Nat.log q (2^m) - Nat.log q (2^n)
  let e (q : ℕ) := j q - 1
  have hd : N+20 < d := by dsimp [d]; omega
  have hpow : 2^d = 16*2^(d-4) := by
    conv_lhs => rw [← show 4+(d-4)=d by omega, pow_add]
    rfl
  have hlarge : N+16 < 2^(d-4) := by
    have h := Nat.lt_two_pow_self (n := d-4)
    omega
  have hBlarge : N < B := by dsimp [B]; omega
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have bounds : ∀ q∈evenBasePrimes, 0<e q ∧ 90*q^(e q+1)<100*B ∧ B<q^(e q+1) := by
    intro q hq
    have hqmin := evenBaseMin q hq
    have hqmax := hpmax ⟨q,hq⟩
    change q ≤ 113 at hqmax
    have hr := recurrence_ratio (show 1<q by omega) (show n≤m by omega) (hbin ⟨q,hq⟩)
    change 100*q^(j q) < 101*2^d ∧ 100*2^d < 101*q^(j q) at hr
    have hj : 2 ≤ j q := by
      by_contra! h
      have hh : q^(j q) ≤ q^1 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at hh
      rw [hpow] at hr
      omega
    have he : e q+1=j q := by dsimp [e]; omega
    have hpowq : q^(j q)=q^(e q)*q := by rw [← he,pow_succ]
    refine ⟨by dsimp [e]; omega, ?_, ?_⟩
    · have hr2 := hr.1
      rw [← he,hpow] at hr2
      dsimp [B]
      omega
    · rw [he]
      have hr2 := hr.2
      rw [hpow] at hr2
      dsimp [B]
      omega
  have hB20 : 20∣B := by
    have h4:4∣2^(d-4):=by
      rw [←show 2^2=4 by decide]
      exact pow_dvd_pow _ (by omega)
    obtain ⟨k,hk⟩:=h4
    exact ⟨3*k,by dsimp [B];rw [hk];ring⟩
  refine ⟨B,e,hBlarge,hB2,hB20,?_,?_,?_,?_⟩
  · exact fun q hq => (bounds q hq).2.1
  · exact fun q hq => (bounds q hq).1
  · intro q hq
    have h := (bounds q hq).2.1
    have hpq:=evenBaseMin q hq
    rw [pow_succ] at h
    have hm:=Nat.mul_le_mul_left (q^(e q)) hpq
    nlinarith
  · exact fun q hq => (bounds q hq).2.2


#print axioms bounded_aligned_endpoints
end Erdos287.FreeLayerLift.Expanded
