import CompactDenseGreedy
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem growth_pow_bound (k:ℕ) (hk:128≤k):
    (16*k+15)*16^k<2*17^k:=by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have h1:16*(16*(k+1)+15)≤17*(16*k+15):=by omega
    rw [pow_succ,pow_succ]
    have h2:=Nat.mul_le_mul_right (16^k) h1
    have h3:=Nat.mul_lt_mul_of_pos_right ih (by decide:0<17)
    nlinarith only [h2,h3]

theorem denseTop_full_large (p:ℕ) (hp:p.Prime) (hlarge:2048≤p):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  have hcard:=denseTop_card_lower p (by omega)
  have hcap:p≤1+8*((denseTopMenu p).card-2*(p/16)):=by omega
  have hsize:2*(p/16)<(denseTopMenu p).card:=by omega
  have hpow:=growth_pow_bound (p/16) (by omega)
  have hpbound:p≤16*(p/16)+15:=by omega
  have hpow':p*16^(p/16)<2*17^(p/16):=(Nat.mul_le_mul_right _ hpbound).trans_lt hpow
  exact full_dense_greedy p hp hsize hcap hpow' (by omega)

#print axioms denseTop_full_large
end Erdos287.FreeLayerLift
