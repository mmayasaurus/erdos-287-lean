import CompactReflectionCoeffDemand
import Mathlib.Data.Nat.Sqrt
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem balanced_coeff_parameters (p K:ℕ) (hK:0 < K) (hp:K < p) :
    let L:ℕ:=Nat.sqrt (p/K)
    0 < L ∧ 0 < K*L ∧ K*L < p ∧ 0 < 4*L ∧ p≤(K*L)*(4*L) ∧
    (4*L*K^2+2*(K*L)*K)/p≤6*K/L ∧
    (K*L)^2+(4*L)*(4*L*K^2+2*(K*L)*K)≤25*K*p := by
  dsimp
  let L:=Nat.sqrt (p/K)
  change 0 < L ∧ 0 < K*L ∧ K*L < p ∧ 0 < 4*L ∧ p≤(K*L)*(4*L) ∧
    (4*L*K^2+2*(K*L)*K)/p≤6*K/L ∧
    (K*L)^2+(4*L)*(4*L*K^2+2*(K*L)*K)≤25*K*p
  have hL:0 < L:=Nat.sqrt_pos.mpr (Nat.div_pos hp.le hK)
  have h1:K*L^2≤p:=by
    have h:=Nat.sqrt_le' (p/K)
    simpa [L,Nat.mul_comm] using (Nat.le_div_iff_mul_le hK).mp h
  have h2:p<K*(L+1)^2:=by
    have h:=Nat.lt_succ_sqrt' (p/K)
    have h':p/K < (L+1)^2:=by simpa [L,Nat.succ_eq_add_one] using h
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hK).mp h'
  have hB:K*L < p:=by
    by_cases h:L=1
    · simpa [h] using hp
    · have htwo:2≤L:=by omega
      have hlt:L < L^2:=by nlinarith
      exact (Nat.mul_lt_mul_of_pos_left hlt hK).trans_le h1
  have hsq:(L+1)^2≤4*L^2:=by nlinarith
  have hcover:p≤(K*L)*(4*L):=by
    calc
      _≤K*(L+1)^2:=h2.le
      _≤K*(4*L^2):=Nat.mul_le_mul_left K hsq
      _=_:=by ring
  have hdiv: (4*L*K^2+2*(K*L)*K)/p≤6*K/L:=by
    let M:ℕ:=(4*L*K^2+2*(K*L)*K)/p
    change M≤6*K/L
    have hm:M*p≤6*L*K^2:=by
      calc
        _≤4*L*K^2+2*(K*L)*K:=Nat.div_mul_le_self _ _
        _=_:=by ring
    have hh:M*(K*L^2)≤6*L*K^2:=(Nat.mul_le_mul_left M h1).trans hm
    have hh':(M*L)*(K*L)≤(6*K)*(K*L):=by nlinarith only [hh]
    have hml:M*L≤6*K:=Nat.le_of_mul_le_mul_right hh' (Nat.mul_pos hK hL)
    exact (Nat.le_div_iff_mul_le hL).mpr hml
  refine ⟨hL,Nat.mul_pos hK hL,hB,by omega,hcover,hdiv,?_⟩
  calc
    _=25*K*(K*L^2):=by ring
    _≤_:=Nat.mul_le_mul_left _ h1

theorem inverse_demand_balanced (p K k:ℕ) [Fact p.Prime] (R D:Finset ℕ)
    (w:ℕ→ℕ) (hK0:0 < K) (hp:K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (hD:D⊆R) (hc:(demandCentre R D w:ZMod p)≠0)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    (2*D.card-(shiftedDemandResidues R D w p).card)^k
      ≤(2*(2*(6*K/(Nat.sqrt (p/K)))+1))^k*((k+1)^(k*2^k)*(25*K*p)) := by
  let L:=Nat.sqrt (p/K)
  obtain ⟨hL,hB,hBp,hW,hcover,hM,hN⟩:=balanced_coeff_parameters p K hK0 hp
  have h:=inverse_demand_coeff_uniform p K (K*L) (4*L) k R D w hp hK hB hBp hW hcover hk hD hc hbad hmin hw
  apply h.trans
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_left
    dsimp [L]
    omega
  · exact Nat.mul_le_mul_left _ hN

#print axioms balanced_coeff_parameters
#print axioms inverse_demand_balanced
end Erdos287
