import CompactMultiSafeEndpoints
import CompactMultiShiftedLocal
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem arbitrary_safe_multi_endpoints_local (I:Finset ℕ) (R:ℕ→ℕ) (H N:ℕ) (hH:2≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    let m:=1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)
    let G:=2*H
    let B₀:=40*(∏ p∈I,p)*G^(m+2*I.sup R+3)*(N+1)
    ∃ B>N,20∣B ∧ B≤B₀*G^m+20 ∧ ¬8∣B ∧ ¬8∣((B+4)/5) ∧
      (∀ p∈I,((B+4)/5)∉multiTopTrim ((B+4)/5) B p (R p) ∧ B∉multiTopTrim ((B+4)/5) B p (R p)) ∧
      ∀ d∈I.biUnion (fun p=>multiTopTrim 1 B p (R p)),d+1∉I.biUnion (fun p=>multiTopTrim 1 B p (R p)) := by
  dsimp only
  let m:=1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)
  let G:=2*H
  let B₀:=40*(∏ p∈I,p)*G^(m+2*I.sup R+3)*(N+1)
  have hG:2≤G:=by dsimp [G];omega
  have hprod:0<∏ p∈I,p:=Finset.prod_pos (fun p hp=>(hP p hp).1.pos)
  have hB:0<B₀:=by dsimp [B₀];positivity
  have hBbig:G^(m+2*I.sup R+3)≤B₀:=by
    dsimp [B₀]
    have h1:=Nat.mul_le_mul_right (G^(m+2*I.sup R+3)) (show 1≤40*(∏ p∈I,p) by omega)
    have h2:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(m+2*I.sup R+3)) (show 1≤N+1 by omega)
    omega
  have hB20:20≤B₀:=by
    have h1:1≤G^(m+2*I.sup R+3):=Nat.one_le_pow _ _ (by omega)
    dsimp [B₀]
    have h2:20≤40*(∏ p∈I,p):=by omega
    have h3:=Nat.mul_le_mul_left (40*(∏ p∈I,p)) h1
    have h4:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(m+2*I.sup R+3)) (show 1≤N+1 by omega)
    omega
  have hRsup:∀ p∈I,R p≤I.sup R:=fun p hp=>Finset.le_sup hp
  have hpow:∀ p∈I,p^(R p+2)<B₀:=by
    intro p hp
    have h1:p^(R p+2)≤G^(I.sup R+2):=
      (Nat.pow_le_pow_left ((hP p hp).2.trans (by dsimp [G];omega)) _).trans
        (Nat.pow_le_pow_right (by omega) (by have :=hRsup p hp;omega))
    have h2:G^(I.sup R+2)<G^(m+2*I.sup R+3):=Nat.pow_lt_pow_right (by omega) (by omega)
    exact h1.trans_lt (h2.trans_le hBbig)
  have hR:∀ p∈I,R p+2≤Nat.log p (B₀+20):=by
    intro p hp
    exact Nat.le_log_of_pow_le (hP p hp).1.one_lt ((hpow p hp).le.trans (by omega))
  let X:=40*(∏ p∈I,p)*G^(m+I.sup R+3)*(N+1)
  let Y:=G*(B₀*G^m+20)
  have hBX:B₀=X*G^(I.sup R):=by
    dsimp [B₀,X]
    rw [show m+2*I.sup R+3=m+I.sup R+3+I.sup R by omega,pow_add]
    ring
  have hXbig:G^(m+I.sup R+3)≤X:=by
    dsimp [X]
    have h1:=Nat.mul_le_mul_right (G^(m+I.sup R+3)) (show 1≤40*(∏ p∈I,p) by omega)
    have h2:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(m+I.sup R+3)) (show 1≤N+1 by omega)
    omega
  have hX:2≤X:=by
    have hh:G^1≤G^(m+I.sup R+3):=Nat.pow_le_pow_right (by omega) (by omega)
    have hh':G≤X:=by simpa using hh.trans hXbig
    omega
  have hy:Y<X*X:=by
    have hbase:G^(m+I.sup R+1)*G^2=G^(m+I.sup R+3):=by rw [←pow_add]
    have hG2:4≤G^2:=by have hh:=Nat.pow_le_pow_left hG 2;omega
    have hfour:4*G^(m+I.sup R+1)≤X:=by
      calc
        4*G^(m+I.sup R+1)≤G^(m+I.sup R+1)*G^2:=by rw [Nat.mul_comm 4];exact Nat.mul_le_mul_left _ hG2
        _≤X:=hbase.trans_le hXbig
    have hpowG:G≤G^(m+I.sup R+1):=by
      have hh:G^1≤G^(m+I.sup R+1):=Nat.pow_le_pow_right (by omega) (by omega)
      simpa using hh
    have hX40:40≤X:=by
      dsimp [X]
      have hh:1≤G^(m+I.sup R+3):=Nat.one_le_pow _ _ (by omega)
      have hh1:=Nat.mul_le_mul_left (40*(∏ p∈I,p)) hh
      have hh2:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(m+I.sup R+3)) (show 1≤N+1 by omega)
      omega
    have heq:Y=X*G^(m+I.sup R+1)+20*G:=by
      dsimp [Y]
      rw [hBX,show m+I.sup R+1=I.sup R+m+1 by omega,pow_add,pow_succ]
      ring
    rw [heq]
    nlinarith
  have hL:∀ p∈I,X≤p^(Nat.log p (B₀+20)-R p+1):=by
    intro p hp
    have hupper:B₀+20<p^(Nat.log p (B₀+20)+1):=Nat.lt_pow_succ_log_self (hP p hp).1.one_lt _
    have hs:Nat.log p (B₀+20)-R p+1+R p=Nat.log p (B₀+20)+1:=by have :=hR p hp;omega
    rw [←hs,pow_add] at hupper
    have hpr:p^R p≤G^(I.sup R):=
      (Nat.pow_le_pow_left ((hP p hp).2.trans (by dsimp [G];omega)) _).trans (Nat.pow_le_pow_right (by omega) (hRsup p hp))
    by_contra! hn
    have hh:=Nat.mul_le_mul hn.le hpr
    have hh':B₀+20<X*G^(I.sup R):=hupper.trans_le hh
    rw [←hBX] at hh'
    omega
  have hU:∀ p∈I,∀ i<m,p^(Nat.log p (B₀*G^i+20)-R p+1)≤Y:=by
    intro p hp i hi
    have hpos:0<B₀*G^i+20:=by omega
    have hp1:1<p:=(hP p hp).1.one_lt
    have hlog:p^(Nat.log p (B₀*G^i+20))≤B₀*G^i+20:=Nat.pow_log_le_self p (by omega)
    have hh:p^(Nat.log p (B₀*G^i+20)-R p+1)≤p^(Nat.log p (B₀*G^i+20)+1):=Nat.pow_le_pow_right (hP p hp).1.pos (by omega)
    rw [pow_succ] at hh
    have hbb:B₀*G^i+20≤B₀*G^m+20:=Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le)) _
    exact hh.trans (by dsimp [Y]; rw [Nat.mul_comm G];exact Nat.mul_le_mul (hlog.trans hbb) ((hP p hp).2.trans (by dsimp [G];omega)))
  have hsmall:G≤B₀:=by
    have hh:G^1≤G^(m+2*I.sup R+3):=Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh.trans hBbig
  have h40:40∣B₀:=by dsimp [B₀];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 40 _) _) _
  have hPdiv:∀ p∈I,5*p∣B₀:=by
    intro p hp
    obtain ⟨w,hw⟩:=Finset.dvd_prod_of_mem id hp
    dsimp [B₀]
    change (∏ p∈I,p)=p*w at hw
    rw [hw]
    exact ⟨8*w*G^(m+2*I.sup R+3)*(N+1),by ring⟩
  obtain ⟨i,hi,hsep⟩:=separated_multi_shifted_endpoints_local I G B₀ 20 m X Y R hG
    (fun p hp=>⟨(hP p hp).1,by dsimp [G];have :=(hP p hp).2;omega⟩)
    (by dsimp [m];omega) hB hB20 (fun p hp=>(show R p≤R p+2 by omega).trans (hR p hp)) hX hy hL hU hsmall
  obtain ⟨h20,h8,hA8,hprotect⟩:=multi_shifted_endpoint_protection B₀ G i H I R hP hB h40 hPdiv (by omega) hpow
  refine ⟨B₀*G^i+20,?_,h20,?_,h8,hA8,hprotect,hsep⟩
  · have hB0:N<B₀:=by
      dsimp [B₀]
      have h:(1:ℕ)≤40*(∏ p∈I,p)*G^(m+2*I.sup R+3):=Nat.succ_le_of_lt (by positivity)
      have hh:=Nat.mul_le_mul_right (N+1) h
      omega
    have h:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i G (by omega))
    omega
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le)) _
#print axioms arbitrary_safe_multi_endpoints_local
end Erdos287.FreeLayerLift
