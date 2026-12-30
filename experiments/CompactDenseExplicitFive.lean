import CompactDenseGreedyFive
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem growth_pow_bound_five (k:ℕ) (hk:66≤k):
    (16*k+15)*10^k<2*11^k:=by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have h1:10*(16*(k+1)+15)≤11*(16*k+15):=by omega
    rw [pow_succ,pow_succ]
    have h2:=Nat.mul_le_mul_right (10^k) h1
    have h3:=Nat.mul_lt_mul_of_pos_right ih (by decide:0<11)
    nlinarith only [h2,h3]

theorem denseTop_full_from1056 (p:ℕ) (hp:p.Prime) (hlarge:1056≤p):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  have hcard:=denseTop_card_lower p (by omega)
  have hcap:p≤1+5*((denseTopMenu p).card-2*(p/16)):=by
    rw [denseTop_card]
    omega
  have hsize:2*(p/16)<(denseTopMenu p).card:=by omega
  have hpow:=growth_pow_bound_five (p/16) (by omega)
  have hpbound:p≤16*(p/16)+15:=by omega
  have hpow':p*10^(p/16)<2*11^(p/16):=(Nat.mul_le_mul_right _ hpbound).trans_lt hpow
  exact full_dense_greedy_five p hp hsize hcap hpow' (by omega)

#print axioms denseTop_full_from1056
end Erdos287.FreeLayerLift
