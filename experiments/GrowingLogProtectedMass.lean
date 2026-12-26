import LogProtectedMass
import GrowingProtectedBudget
open Filter
open scoped BigOperators Topology
namespace Erdos287
set_option maxHeartbeats 1500000

/-- One uniform choice of logarithmically many watched primes over
each scale band. All sieve and reserve budgets are automatic. -/
theorem eventually_growing_log_protected_mass :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(4*r)≤M→M<2^(4*(r+1))→
      let A:=4*r^3
      let K:=max ((64*A*r)^2) (16*A*2^r)
      let B:=4*(r^2+2*r+1)
      let L:=4*(r+1)
      ∀ z:ℚ,
      a∉highPowerProductPool P B L → M∉highPowerProductPool P B L →
      (∀ p∈P,∀ q∈P,p≠q → ∀ (i j u v:ℕ),
        (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
        (M ≤ B*p^i) → (M ≤ B*q^j) → (u*p^i+1 ≠ v*q^j)) →
      ((z:ℝ)+((r*K+r*Nat.log 2 M:ℕ):ℝ)/a≤Real.log ((M+1:ℕ):ℝ)-Real.log (a:ℝ)) →
      ((Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹)/2+3/(a:ℝ)
        + ((3*(r*K+(2*(r*Nat.log 2 M)+1)*r^2*(r*Nat.log 2 M)) :ℕ):ℝ)/a≤(z:ℝ)) →
      ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
        |(∑ d∈S,(1:ℚ)/d)-z|≤((r*Nat.log 2 M+1:ℕ):ℚ)/a := by
  classical
  filter_upwards [eventually_prime_count_quadratic,eventually_square_sieve_budget,
    eventually_growing_protected_budget,eventually_gt_atTop (0:ℕ)] with r hπ hb hj hr
  have hcard:r≤(Nat.primesLE (r^2)).card:=by rwa [Nat.primesLE_card_eq_primeCounting]
  obtain ⟨P,hPsub,hPcard⟩:=Finset.exists_subset_card_eq hcard
  have hP:∀ p∈P,p.Prime ∧ p≤r^2:=fun p hp=>⟨Nat.prime_of_mem_primesLE (hPsub hp),Nat.le_of_mem_primesLE (hPsub hp)⟩
  refine ⟨P,hPcard,hP,?_⟩
  intro a M ha hw hMlo hMhi A K B L z haE hME hgap hhi hlo
  have hPne:P.Nonempty:=Finset.card_pos.mp (by rw [hPcard];exact hr)
  have hA0:0<A:=by dsimp [A];positivity
  have hA:∀ p∈P,4*p*P.card≤A:=by
    intro p hp
    rw [hPcard]
    dsimp [A]
    calc
      _≤4*r^2*r:=Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 (hP p hp).2)
      _=_:=by ring
  have hK:(64*A*P.card)^2≤K:=by rw [hPcard];exact le_max_left _ _
  have hKe:16*A*2^P.card≤K:=by rw [hPcard];exact le_max_right _ _
  have hMK:16*P.card*K*A≤M:=by rw [hPcard];exact hb.1.trans hMlo
  have hMs:K*K<M:=hb.2.trans_le hMlo
  have hJ:32*A*(2*P.card+2*(P.card*Nat.log 2 M)+1)≤K:=by rw [hPcard];exact hj M hMhi
  have hB:∀ p∈P,4*(p+2*P.card+1)≤B:=by
    intro p hp
    rw [hPcard]
    dsimp [B]
    gcongr
    exact (hP p hp).2
  have hL:∀ p∈P,Nat.log p M+1≤L:=by
    intro p hp
    have hlog:Nat.log 2 M<4*(r+1):=by
      by_contra! hh
      exact (not_le_of_gt hMhi) ((Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_log_le_self 2 (by omega)))
    have hl:=Nat.log_anti_left (by decide) (hP p hp).1.two_le (n:=M)
    dsimp [L]
    omega
  have hh:=log_protected_mass_outside_exceptions P a M K A B (r^2) L z ha hw hA0
    (fun p hp=>(hP p hp).1) hPne hA hK hKe hMK hMs hJ hB (fun p hp=>(hP p hp).2) hL haE hME hgap
  rw [hPcard] at hh
  exact hh hhi hlo
#print axioms eventually_growing_log_protected_mass
end Erdos287
