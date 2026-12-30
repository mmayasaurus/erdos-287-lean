import CompactTrimSafeEndpoints
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem arbitrary_safe_top_endpoints (I:Finset ℕ) (H N:ℕ) (hH:2≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    let m:=1+∑ t∈I.product I,2*(t.1-1)*(t.2-1)
    let G:=2*H
    let B₀:=40*(∏ p∈I,p)*G^(m*G+2)*(N+1)
    ∃ B>N,20∣B ∧ B≤B₀*G^m+20 ∧ ¬8∣B ∧ ¬8∣((B+4)/5) ∧
      (∀ p∈I,((B+4)/5)∉oddTopTrim ((B+4)/5) B p ∧ B∉oddTopTrim ((B+4)/5) B p) ∧
      ∀ d∈I.biUnion (oddTopTrim 1 B),d+1∉I.biUnion (oddTopTrim 1 B) := by
  dsimp only
  let m:=1+∑ t∈I.product I,2*(t.1-1)*(t.2-1)
  let G:=2*H
  let B₀:=40*(∏ p∈I,p)*G^(m*G+2)*(N+1)
  have hG:2≤G:=by dsimp [G];omega
  have hprod:0<∏ p∈I,p:=Finset.prod_pos (fun p hp=>(hP p hp).1.pos)
  have hB:0<B₀:=by dsimp [B₀];positivity
  have hBbig:G^(m*G+2)≤B₀:=by
    dsimp [B₀]
    have h1:=Nat.mul_le_mul_right (G^(m*G+2)) (show 1≤40*(∏ p∈I,p) by omega)
    have h2:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(m*G+2)) (show 1≤N+1 by omega)
    omega
  have hB20:20≤B₀:=by
    have h1:1≤G^(m*G+2):=Nat.one_le_pow _ _ (by omega)
    dsimp [B₀]
    have h2:20≤40*(∏ p∈I,p):=by omega
    have h3:=Nat.mul_le_mul_left (40*(∏ p∈I,p)) h1
    have h4:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(m*G+2)) (show 1≤N+1 by omega)
    omega
  have hbig:∀ p∈I,∀ q∈I,p≠q→q^(m*G)+1<p^(Nat.log p (B₀+20)):=by
    intro p hp q hq hn
    have hp0:0<p:=(hP p hp).1.pos
    have hpB:p≤B₀:=(hP p hp).2.trans ((show H≤G^(m*G+2) from by
      calc
        H≤G^1:=by simp [G];omega
        _≤G^(m*G+2):=Nat.pow_le_pow_right (by omega) (by omega)).trans hBbig)
    have hupper:B₀+20<p^(Nat.log p (B₀+20)+1):=Nat.lt_pow_succ_log_self (hP p hp).1.one_lt _
    rw [pow_succ] at hupper
    have hh:q^(m*G)≤G^(m*G):=Nat.pow_le_pow_left ((hP q hq).2.trans (show H≤G by dsimp [G];omega)) _
    have hmul:(q^(m*G)+1)*p≤G^(m*G+2):=by
      rw [show m*G+2=m*G+2 by rfl,pow_add]
      have hpow:1≤G^(m*G):=Nat.one_le_pow _ _ (by omega)
      have hh':q^(m*G)+1≤G^(m*G)*2:=by omega
      calc
        (q^(m*G)+1)*p≤(G^(m*G)*2)*G:=Nat.mul_le_mul hh' ((hP p hp).2.trans (show H≤G by dsimp [G];omega))
        _≤G^(m*G)*G^2:=by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (by nlinarith)
    by_contra! hn'
    have h:=Nat.mul_le_mul_right p hn'
    omega
  have hsmall:G≤B₀:=by
    have hh:G^1≤G^(m*G+2):=Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh.trans hBbig
  have h40:40∣B₀:=by dsimp [B₀];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 40 _) _) _
  have hPdiv:∀ p∈I,5*p∣B₀:=by
    intro p hp
    obtain ⟨w,hw⟩:=Finset.dvd_prod_of_mem id hp
    dsimp [B₀]
    change (∏ p∈I,p)=p*w at hw
    rw [hw]
    exact ⟨8*w*G^(m*G+2)*(N+1),by ring⟩
  have hpow:∀ p∈I,p^2<B₀:=by
    intro p hp
    have h1:p^2≤G^2:=Nat.pow_le_pow_left ((hP p hp).2.trans (by dsimp [G];omega)) _
    have hm0:0<m:=by dsimp [m];omega
    have hmul:=Nat.mul_pos hm0 (show 0<G by omega)
    have h2:G^2<G^(m*G+2):=Nat.pow_lt_pow_right (by omega) (by omega)
    exact h1.trans_lt (h2.trans_le hBbig)
  obtain ⟨i,hi,hsep⟩:=separated_shifted_endpoints I G B₀ 20 m hG
    (fun p hp=>⟨(hP p hp).1,by dsimp [G];have :=(hP p hp).2;omega⟩)
    (by dsimp [m];omega) hB hB20 hbig hsmall
  obtain ⟨h20,h8,hA8,hprotect⟩:=shifted_endpoint_protection B₀ G i H I hP hB h40 hPdiv (by omega) hpow
  refine ⟨B₀*G^i+20,?_,h20,?_,h8,hA8,hprotect,hsep⟩
  · have hB0:N<B₀:=by
      dsimp [B₀]
      have h:(1:ℕ)≤40*(∏ p∈I,p)*G^(m*G+2):=Nat.succ_le_of_lt (by positivity)
      have hh:=Nat.mul_le_mul_right (N+1) h
      omega
    have h:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i G (by omega))
    omega
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le)) _
#print axioms arbitrary_safe_top_endpoints
end Erdos287.FreeLayerLift
