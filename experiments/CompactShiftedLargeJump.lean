import CompactShiftedEndpointLogSharp
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem shifted_endpoint_large_jump (G B C p K i j:ℕ) (hG:2≤G) (hB:0<B)
    (hC:C≤B) (hp:2≤p) (hGK:2*p*(K+1)≤G) (hij:i<j) :
    let e:=Nat.log p (B*G^i+C)
    let f:=Nat.log p (B*G^j+C)
    K<p^(f-e) ∧ e<f := by
  dsimp only
  let U:=B*G^i+C
  let V:=B*G^j+C
  let e:=Nat.log p U
  let f:=Nat.log p V
  have hU:0<U:=by dsimp [U];positivity
  have hV:0<V:=by dsimp [V];positivity
  have he:p^e≤U:=Nat.pow_log_le_self _ hU.ne'
  have hf:p^f≤V:=Nat.pow_log_le_self _ hV.ne'
  have hfU:V<p^(f+1):=Nat.lt_pow_succ_log_self (by omega) _
  have hpow:G^(i+1)≤G^j:=Nat.pow_le_pow_right (by omega) (by omega)
  have hUi:U≤2*(B*G^i):=by
    have hh:=Nat.mul_le_mul_left B (Nat.one_le_pow i G (by omega))
    dsimp [U];omega
  have hUV:p*(K+1)*U≤V:=by
    calc
      _≤p*(K+1)*(2*(B*G^i)):=Nat.mul_le_mul_left _ hUi
      _=(B*G^i)*(2*p*(K+1)):=by ring
      _≤(B*G^i)*G:=Nat.mul_le_mul_left _ hGK
      _=B*G^(i+1):=by rw [pow_succ];ring
      _≤B*G^j:=Nat.mul_le_mul_left _ hpow
      _≤V:=by dsimp [V];omega
  have hef:e≤f:=by
    apply Nat.log_mono_right
    dsimp [U,V]
    have h:=Nat.mul_le_mul_left B (Nat.pow_le_pow_right (show 0<G by omega) hij.le)
    omega
  have h1:p*(K+1)*p^e<p^(f+1):=(Nat.mul_le_mul_left _ he).trans_lt (hUV.trans_lt hfU)
  have hs:f+1=e+(f-e)+1:=by omega
  rw [hs,pow_succ,pow_add] at h1
  have hp0:0<p:=by omega
  have hpe:0<p^e:=pow_pos hp0 _
  have h2:p^e*p*(K+1)<p^e*p*p^(f-e):=by nlinarith only [h1]
  have h3:K+1<p^(f-e):= (Nat.lt_of_mul_lt_mul_left h2)
  change K<p^(f-e) ∧ e<f
  refine ⟨by omega,?_⟩
  by_contra! hn
  have hh:f=e:=by omega
  rw [hh,Nat.sub_self,pow_zero] at h3
  omega
#print axioms shifted_endpoint_large_jump
end Erdos287.FreeLayerLift
