import CompactMultiSafeEndpoints
import CompactGlobalShiftedEndpoints
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem arbitrary_safe_multi_endpoints_global (I:Finset ℕ) (R:ℕ→ℕ) (H N U:ℕ) (hH:2≤H)
    (hP:∀ p∈I,p.Prime∧p≤H)
    (global:∀ p∈I,∀q∈I,p≠q→∀ k l:ℕ,0<k→0<l→∀ c:ℤ,c=1∨c= -1→
      ∀ V:Finset (ℕ×ℕ),(∀ t∈V,(k:ℤ)*p^t.1-(l:ℤ)*q^t.2=c)→V.card≤U):
    let m:=1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)*U
    let G:=2*H
    let B₀:=40*(∏ p∈I,p)*G^(I.sup R+3)*(N+1)
    ∃ B>N,20∣B ∧ B≤B₀*G^m+20 ∧ ¬8∣B ∧ ¬8∣((B+4)/5) ∧
      (∀ p∈I,((B+4)/5)∉multiTopTrim ((B+4)/5) B p (R p) ∧ B∉multiTopTrim ((B+4)/5) B p (R p)) ∧
      ∀ d∈I.biUnion (fun p=>multiTopTrim 1 B p (R p)),d+1∉I.biUnion (fun p=>multiTopTrim 1 B p (R p)) := by
  dsimp only
  let m:=1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)*U
  let G:=2*H
  let B₀:=40*(∏ p∈I,p)*G^(I.sup R+3)*(N+1)
  have hG:2≤G:=by dsimp [G];omega
  have hprod:0<∏ p∈I,p:=Finset.prod_pos (fun p hp=>(hP p hp).1.pos)
  have hB:0<B₀:=by dsimp [B₀];positivity
  have hBbig:G^(I.sup R+3)≤B₀:=by
    dsimp [B₀]
    have h1:=Nat.mul_le_mul_right (G^(I.sup R+3)) (show 1≤40*(∏ p∈I,p) by omega)
    have h2:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(I.sup R+3)) (show 1≤N+1 by omega)
    omega
  have hB20:20≤B₀:=by
    have h1:1≤G^(I.sup R+3):=Nat.one_le_pow _ _ (by omega)
    dsimp [B₀]
    have h2:20≤40*(∏ p∈I,p):=by omega
    have h3:=Nat.mul_le_mul_left (40*(∏ p∈I,p)) h1
    have h4:=Nat.mul_le_mul_left (40*(∏ p∈I,p)*G^(I.sup R+3)) (show 1≤N+1 by omega)
    omega
  have hRsup:∀ p∈I,R p≤I.sup R:=fun p hp=>Finset.le_sup hp
  have hpow:∀ p∈I,p^(R p+2)<B₀:=by
    intro p hp
    have h1:p^(R p+2)≤G^(I.sup R+2):=
      (Nat.pow_le_pow_left ((hP p hp).2.trans (by dsimp [G];omega)) _).trans
        (Nat.pow_le_pow_right (by omega) (by have :=hRsup p hp;omega))
    have h2:G^(I.sup R+2)<G^(I.sup R+3):=Nat.pow_lt_pow_right (by omega) (by omega)
    exact h1.trans_lt (h2.trans_le hBbig)
  have hR:∀ p∈I,R p+2≤Nat.log p (B₀+20):=by
    intro p hp
    exact Nat.le_log_of_pow_le (hP p hp).1.one_lt ((hpow p hp).le.trans (by omega))
  have hsmall:G≤B₀:=by
    have hh:G^1≤G^(I.sup R+3):=Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh.trans hBbig
  have h40:40∣B₀:=by dsimp [B₀];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 40 _) _) _
  have hPdiv:∀ p∈I,5*p∣B₀:=by
    intro p hp
    obtain ⟨w,hw⟩:=Finset.dvd_prod_of_mem id hp
    dsimp [B₀]
    change (∏ p∈I,p)=p*w at hw
    rw [hw]
    exact ⟨8*w*G^(I.sup R+3)*(N+1),by ring⟩
  obtain ⟨i,hi,hsep⟩:=separated_multi_shifted_endpoints_global I G B₀ 20 m U R hG
    (fun p hp=>⟨(hP p hp).1,by dsimp [G];have :=(hP p hp).2;omega⟩)
    (by dsimp [m];omega) hB hB20 (fun p hp=>(show R p≤R p+2 by omega).trans (hR p hp)) global hsmall
  obtain ⟨h20,h8,hA8,hprotect⟩:=multi_shifted_endpoint_protection B₀ G i H I R hP hB h40 hPdiv (by omega) hpow
  refine ⟨B₀*G^i+20,?_,h20,?_,h8,hA8,hprotect,hsep⟩
  · have hB0:N<B₀:=by
      dsimp [B₀]
      have h:(1:ℕ)≤40*(∏ p∈I,p)*G^(I.sup R+3):=Nat.succ_le_of_lt (by positivity)
      have hh:=Nat.mul_le_mul_right (N+1) h
      omega
    have h:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i G (by omega))
    omega
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi.le)) _
#print axioms arbitrary_safe_multi_endpoints_global
end Erdos287.FreeLayerLift
