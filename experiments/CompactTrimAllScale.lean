import CompactTrimEndpointExistence
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem arbitrary_separated_top_endpoints (I:Finset ℕ) (H N:ℕ) (hH:2≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    let m:=1+∑ t∈I.product I,2*(t.1-1)*(t.2-1)
    let B₀:=20*H^(m*H+2)*(N+1)
    ∃ B>N,20∣B ∧ B≤B₀*H^m ∧
      ∀ d∈I.biUnion (oddTopTrim 1 B),d+1∉I.biUnion (oddTopTrim 1 B) := by
  dsimp only
  let m:=1+∑ t∈I.product I,2*(t.1-1)*(t.2-1)
  let B₀:=20*H^(m*H+2)*(N+1)
  have hB:0<B₀:=by dsimp [B₀];positivity
  have hBbig: H^(m*H+2)≤B₀:=by
    dsimp [B₀]
    have h1:=Nat.mul_le_mul_right (H^(m*H+2)) (show 1≤20 by decide)
    have h2:=Nat.mul_le_mul_left (20*H^(m*H+2)) (show 1≤N+1 by omega)
    omega
  have hbig:∀ p∈I,∀ q∈I,p≠q→q^(m*H)+1<p^(Nat.log p B₀):=by
    intro p hp q hq hn
    have hp0:0<p:=(hP p hp).1.pos
    have hpB:p≤B₀:=(hP p hp).2.trans ((show H≤H^(m*H+2) from by
      calc
        H=H^1:=by simp
        _≤H^(m*H+2):=Nat.pow_le_pow_right (by omega) (by omega)).trans hBbig)
    have hupper:B₀<p^(Nat.log p B₀+1):=Nat.lt_pow_succ_log_self (hP p hp).1.one_lt B₀
    rw [pow_succ] at hupper
    have hh:q^(m*H)≤H^(m*H):=Nat.pow_le_pow_left (hP q hq).2 _
    have hmul:(q^(m*H)+1)*p≤H^(m*H+2):=by
      rw [show m*H+2=m*H+2 by rfl,pow_add]
      have hpow:1≤H^(m*H):=Nat.one_le_pow _ _ (by omega)
      have hh':q^(m*H)+1≤H^(m*H)*2:=by omega
      calc
        (q^(m*H)+1)*p≤(H^(m*H)*2)*H:=Nat.mul_le_mul hh' (hP p hp).2
        _≤H^(m*H)*H^2:=by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (by nlinarith)
    by_contra! hn'
    have h:=Nat.mul_le_mul_right p hn'
    omega
  have hsmall:H≤B₀:=by
    have hh:H^1≤H^(m*H+2):=Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh.trans hBbig
  obtain ⟨i,hi,hsep⟩:=separated_top_endpoints I H B₀ m hH hP (by dsimp [m];omega) hB hbig hsmall
  refine ⟨B₀*H^i,?_,?_,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le),hsep⟩
  · have hB0:N<B₀:=by
      dsimp [B₀]
      have h:(1:ℕ)≤20*H^(m*H+2):=Nat.succ_le_of_lt (by positivity)
      have hh:=Nat.mul_le_mul_right (N+1) h
      omega
    have h:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i H (by omega))
    omega
  · exact dvd_mul_of_dvd_left (show 20∣B₀ by dsimp [B₀];exact dvd_mul_of_dvd_left (dvd_mul_right 20 _) _) _
#print axioms arbitrary_separated_top_endpoints
end Erdos287.FreeLayerLift
