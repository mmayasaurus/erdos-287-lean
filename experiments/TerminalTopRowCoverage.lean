import EventuallyGeneralHeightCoverage
import PowerLayerNormalization
open Filter
open scoped Topology BigOperators
namespace Erdos287

def maximalRowPool (a M p:ℕ) : Finset ℕ :=
  Finset.Icc ((a+p^Nat.log p M-1)/p^Nat.log p M) (M/p^Nat.log p M)

/-- Maximal prime-power cofactor height is always strictly less
than its base prime, including proper prime powers. -/
theorem maximal_height_lt_prime (M p:ℕ) (hp:p.Prime) :
    M/p^Nat.log p M<p := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
  rw [←pow_succ']
  exact Nat.lt_pow_succ_log_self hp.one_lt _

theorem maximal_row_pool_bounds (a M p:ℕ) (hp:p.Prime) (ha:0<a)
    (c:ℕ) (hc:c∈maximalRowPool a M p) :
    0<c ∧ c≤M/p^Nat.log p M ∧ c.Coprime p ∧
      a≤p^Nat.log p M*c ∧ p^Nat.log p M*c≤M := by
  let Q:=p^Nat.log p M
  have hQ:0<Q:=pow_pos hp.pos _
  obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hc
  change (a+Q-1)/Q≤c at hl
  change c≤M/Q at hu
  have hmin:a≤Q*c:=by
    have h:=Nat.div_add_mod (a+Q-1) Q
    have hr:=Nat.mod_lt (a+Q-1) hQ
    have hm:=Nat.mul_le_mul_left Q hl
    omega
  have hc0:0<c:=by
    by_contra! h
    have h0:c=0:=by omega
    simp [h0] at hmin
    omega
  have hcp:c<p:=hu.trans_lt (maximal_height_lt_prime M p hp)
  exact ⟨hc0,hu,(hp.coprime_iff_not_dvd.mpr (fun h=>by have :=Nat.le_of_dvd hc0 h;omega)).symm,hmin,
    by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hQ).mp hu⟩

/-- A terminal half-interval has at least half of the cofactor
height, and prescribed exclusions cost only their cardinality. -/
theorem maximal_row_pool_half (a M p:ℕ) (hp:p.Prime) (ha:2*a≤M)
    (F:Finset ℕ) :
    M/p^Nat.log p M≤2*((maximalRowPool a M p\F).card+F.card) := by
  classical
  let Q:=p^Nat.log p M
  have hQ:0<Q:=pow_pos hp.pos _
  have htop:(a+Q-1)/Q≤(M/Q)/2+1:=by
    apply (Nat.div_le_iff_le_mul_add_pred hQ).2
    have hdiv:=Nat.mod_add_div M Q
    have hmd:=Nat.mod_lt M hQ
    have hq:M/Q≤2*((M/Q)/2)+1:=by omega
    have hm:=Nat.mul_le_mul_left Q hq
    have hdiv2:M<Q*(M/Q+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    have hm2:Q*(M/Q+1)≤2*(Q*((M/Q)/2+1)):=by
      have he:=Nat.mul_le_mul_left Q (show M/Q+1≤2*((M/Q)/2+1) by omega)
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using he
    omega
  let S:=maximalRowPool a M p
  have hc:S.card=M/Q+1-(a+Q-1)/Q:=by simp [S,maximalRowPool,Q]
  have hs:S.card≤(S\F).card+F.card:=by
    have hh:=Finset.card_sdiff_add_card_inter S F
    have hl:=Finset.card_le_card (show S∩F⊆F from Finset.inter_subset_right)
    omega
  change M/Q≤2*((S\F).card+F.card)
  omega

/-- All prescribed targets are attainable in maximal prime-power
rows of sufficiently large height, including after a small blocked
set is removed. The divisor and energy estimates are internal. -/
theorem eventually_maximal_row_targets (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ a p:ℕ,0<a→2*a≤M→p.Prime→p≤M→2^k≤M/p^Nat.log p M→
      ∀ F:Finset ℕ,4*F.card≤M/p^Nat.log p M→
      ∀ r:ZMod p,∃ S⊆maximalRowPool a M p\F,(∑ c∈S,(c:ZMod p)⁻¹)=r := by
  filter_upwards [eventually_general_height_targets t ht] with k hk
  intro M B hM hB a p ha half hp hpM hheight F hf
  have hN:=maximal_row_pool_half a M p hp half F
  exact hk M B hM hB p (M/p^Nat.log p M) hp.pos hpM (maximal_height_lt_prime M p hp).le
    hheight _ (fun c hc=>by
      obtain ⟨h1,h2,h3,_,_⟩:=maximal_row_pool_bounds a M p hp ha c (Finset.mem_sdiff.mp hc).1
      exact ⟨h1,h2,h3⟩) (by omega)
#print axioms maximal_height_lt_prime
#print axioms maximal_row_pool_bounds
#print axioms maximal_row_pool_half
#print axioms eventually_maximal_row_targets
end Erdos287
