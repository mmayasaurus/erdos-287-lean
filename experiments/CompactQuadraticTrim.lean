import CompactAdaptedRowwiseSupply
namespace Erdos287.FreeLayerLift
theorem rowwise_trim_bound (H A:ℕ) (hH:8≤H):
    let T:=2*(A+2*max H 8)+3
    let V:=max (Nat.log 2 (H*T)) (Nat.log 2 (max H 8))
    max (8*H) (2^(V+3)) ≤ 8*H*(2*(A+2*H)+3) := by
  dsimp only
  rw [max_eq_left hH]
  let T:=2*(A+2*H)+3
  have hT:1≤T:=by dsimp [T];omega
  have hHT: H≤H*T:=by simpa using Nat.mul_le_mul_left H hT
  have hlog:Nat.log 2 H≤Nat.log 2 (H*T):=Nat.log_mono_right hHT
  change max (8*H) (2^(max (Nat.log 2 (H*T)) (Nat.log 2 H)+3))≤8*H*T
  rw [max_eq_left hlog,pow_add]
  have hpow:2^(Nat.log 2 (H*T))≤H*T:=Nat.pow_log_le_self _ (by positivity)
  apply max_le
  · exact Nat.mul_le_mul_left 8 hHT |>.trans_eq (by ring)
  · have hh:=Nat.mul_le_mul_right (2^3) hpow
    exact hh.trans_eq (by ring)
#print axioms rowwise_trim_bound
end Erdos287.FreeLayerLift
