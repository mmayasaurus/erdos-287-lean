import CompactWideRecurrence
import CompactExpandedMenuRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
open CompactWideRecurrence

theorem even_recurrent_endpoints (N : ℕ) :
    ∃ B : ℕ, ∃ e : ℕ → ℕ, N < B ∧ 2 ≤ B ∧
      (∀ p∈evenBasePrimes,∀ k∈evenK p,p^(e p)*k<B) ∧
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
  have bounds : ∀ q∈evenBasePrimes, 0<e q ∧ (∀ k∈evenK q,k*q^(e q)<B) ∧ B<q^(e q+1) := by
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
    · intro k hk
      have hr2 := hr.1
      rw [hpowq,hpow] at hr2
      have hqmul := Nat.mul_le_mul_left (q^(e q)) (evenK_ratio q hq k hk)
      dsimp [B]
      nlinarith
    · rw [he]
      have hr2 := hr.2
      rw [hpow] at hr2
      dsimp [B]
      omega
  refine ⟨B,e,hBlarge,hB2,?_,?_,?_,?_⟩
  · intro q hq k hk
    simpa [Nat.mul_comm] using (bounds q hq).2.1 k hk
  · exact fun q hq => (bounds q hq).1
  · intro q hq
    have h := (bounds q hq).2.1 2 (by
      simp [evenBasePrimes] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    omega
  · exact fun q hq => (bounds q hq).2.2

theorem even_arbitrarily_large (N : ℕ) :
    ∃ B > N, ∃ S⊆Finset.Icc 2 B, compactGapSafe S 2 B ∧
      ∀ p∈evenBasePrimes,(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ) := by
  obtain ⟨B,e,hN,h2,hB,hpos,hlo,hhi⟩ := even_recurrent_endpoints N
  obtain ⟨S,hS,hg,hm⟩ := even_fixed_prime_exists B e h2 hB hpos hlo hhi
  refine ⟨B,hN,S,hS,hg,?_⟩
  intro p hp
  rw [Nat.log_eq_of_pow_le_of_lt_pow (hlo p hp) (hhi p hp)]
  exact hm p hp

#print axioms even_recurrent_endpoints
#print axioms even_arbitrarily_large
end Erdos287.FreeLayerLift.Expanded
