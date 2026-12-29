import CompactRecurrenceEffective
import CompactGenericRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
open CompactWideRecurrence

theorem effective_aligned_endpoints (F:TopMenuFamily) (N : ℕ) :
    ∃ B : ℕ, ∃ e : ℕ → ℕ, N < B ∧ B≤15*2^((100*(F.primes.sup id))^F.primes.card*(N+F.primes.sup id+21)) ∧ 2 ≤ B ∧ 20∣B ∧
      (∀ p∈F.primes,90*p^(e p+1)<100*B) ∧
      (∀ p∈F.primes,0<e p) ∧
      (∀ p∈F.primes,p^(e p)≤B) ∧
      (∀ p∈F.primes,B<p^(e p+1)) := by
  let ι := {p : ℕ // p ∈ F.primes}
  let p : ι → ℕ := Subtype.val
  have hp : ∀ i, 1 < p i := fun i => (F.prime _ i.property).one_lt
  let L:=F.primes.sup id
  have hpmax : ∀ i, p i ≤ L := by
    intro i
    exact Finset.le_sup (f:=id) i.property
  letI : Fintype ι:=FinsetCoe.fintype F.primes
  obtain ⟨n,m,hnm,hm,hbin⟩ := recurrence_indices_bounded p hp L hpmax (N+L+20)
  have hc:Fintype.card ι=F.primes.card:=by simp [ι]
  rw [hc] at hm
  rw [show N+L+20+1=N+L+21 by omega] at hm
  let d := m-n
  let B := 15*2^(d-4)
  let j (q : ℕ) := Nat.log q (2^m) - Nat.log q (2^n)
  let e (q : ℕ) := j q - 1
  have hd : N+L+20 < d := by dsimp [d]; omega
  have hpow : 2^d = 16*2^(d-4) := by
    conv_lhs => rw [← show 4+(d-4)=d by omega, pow_add]
    rfl
  have hlarge : N+L+16 < 2^(d-4) := by
    have h := Nat.lt_two_pow_self (n := d-4)
    omega
  have hBlarge : N < B := by dsimp [B]; omega
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have bounds : ∀ q∈F.primes, 0<e q ∧ 90*q^(e q+1)<100*B ∧ B<q^(e q+1) := by
    intro q hq
    have hqmin := F.min_prime q hq
    have hqmax := hpmax ⟨q,hq⟩
    change q ≤ L at hqmax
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
  have hbound:B≤15*2^((100*L)^F.primes.card*(N+L+21)):=by
    dsimp [B]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    dsimp [d]
    omega
  refine ⟨B,e,hBlarge,hbound,hB2,hB20,?_,?_,?_,?_⟩
  · exact fun q hq => (bounds q hq).2.1
  · exact fun q hq => (bounds q hq).1
  · intro q hq
    have h := (bounds q hq).2.1
    have hpq:=F.min_prime q hq
    rw [pow_succ] at h
    have hm:=Nat.mul_le_mul_left (q^(e q)) hpq
    nlinarith
  · exact fun q hq => (bounds q hq).2.2


#print axioms effective_aligned_endpoints
end Erdos287.FreeLayerLift.TopMenuFamily
