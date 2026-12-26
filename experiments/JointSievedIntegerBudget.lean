import JointLargeScaleBudget
import JointActualSievedDigitStep
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- The explicit real budget supplies a concrete integer reserve
size even after rounding down and reserving interval endpoints.
The scale comparison is stated with x=M/d (a real ratio). -/
theorem joint_sieved_integer_budget (M a d C r K p:ℕ)
    (hd:0<d) (hC:0<C) (hr:0<r) (hwide:2*a<M)
    (hp:0<p) (hpC:4*p*r≤C)
    (hK:(64*C*r)^2≤K) (hKexp:16*C*2^r≤K) (hMK:16*r*K*C≤M)
    (hxK:((K:ℕ):ℝ)<(M:ℝ)/d)
    (hlog:Real.logb 2 ((M:ℝ)/d)≤Real.sqrt ((M:ℝ)/d))
    (P:Finset ℕ) (Q:ℕ→ℕ)
    (hP:P.card+1≤r) (hQ:∀ q∈P,0<Q q ∧ M≤K*Q q)
    (g:ℕ) (hg:(g:ℝ)≤(r:ℝ)*(1+Real.logb 2 ((M:ℝ)/d))) :
    ∃ B X:ℕ,0<B ∧ a+d*p*X<M ∧
      (∑ q∈P,2*(M/(d*Q q)+1))+2*g<B ∧
      (B:ℚ)≤(X:ℚ)/(P.card+1:ℕ)-(2:ℚ)^P.card := by
  classical
  let x:ℝ:=(M:ℝ)/d
  have hd':(0:ℝ)<d:=by exact_mod_cast hd
  have hC':(1:ℝ)≤C:=by exact_mod_cast hC
  have hr':(1:ℝ)≤r:=by exact_mod_cast hr
  have hM:0<M:=by omega
  have hx:0<x:=by dsimp [x];positivity
  have hKr:(64*(C:ℝ)*(r:ℝ))^2≤K:=by exact_mod_cast hK
  have hKe:(16:ℝ)*C*2^r≤K:=by exact_mod_cast hKexp
  have hMK':16*(r:ℝ)*(K:ℝ)*(C:ℝ)≤M:=by exact_mod_cast hMK
  have hKpos:0<K:=by
    have h:0<(64*C*r)^2:=by positivity
    exact h.trans_le hK
  have hx1:1≤x:=by
    have hh:(1:ℝ)≤K:=by exact_mod_cast hKpos
    exact hh.trans hxK.le
  have hlog0:0≤Real.logb 2 x:=Real.logb_nonneg (by norm_num) hx1
  let V:=∑ q∈P,2*(M/(d*Q q)+1)
  have hV:(V:ℝ)≤2*r+2*(r:ℝ)*K*x/M:=by
    have hsum: (V:ℝ)≤∑ q∈P, (2+2*(K:ℝ)*x/M):=by
      dsimp [V]
      push_cast
      apply Finset.sum_le_sum
      intro q hq
      have hqpos:(0:ℝ)<Q q:=by exact_mod_cast (hQ q hq).1
      have hm:(M:ℝ)≤(K:ℝ)*Q q:=by exact_mod_cast (hQ q hq).2
      have hdp:0<d*Q q:=Nat.mul_pos hd (hQ q hq).1
      have hdiv:((M/(d*Q q):ℕ):ℝ)≤(M:ℝ)/((d:ℝ)*Q q):=by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast (by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.div_mul_le_self M (d*Q q))
      have hX: (M:ℝ)/((d:ℝ)*Q q)≤(K:ℝ)*x/M:=by
        dsimp [x]
        apply (div_le_div_iff₀ (by positivity) (by positivity : (0:ℝ)<M)).2
        have hmul:=mul_le_mul_of_nonneg_right hm (show 0≤(M:ℝ) by positivity)
        field_simp
        nlinarith
      calc
        _≤2*((K:ℝ)*x/M+1):=mul_le_mul_of_nonneg_left (add_le_add_left (hdiv.trans hX) 1) (by norm_num)
        _=_:=by ring
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    have hp':(P.card:ℝ)≤r:=by exact_mod_cast (show P.card≤r by omega)
    have hnr:0≤2+2*(K:ℝ)*x/M:=by positivity
    have ht:=mul_le_mul_of_nonneg_right hp' hnr
    calc
      _≤(r:ℝ)*(2+2*(K:ℝ)*x/M):=hsum.trans ht
      _=_:=by ring
  let B:=V+2*g+1
  let X:=M/(4*d*p)
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  have hCR:4*(p:ℝ)*r≤C:=by exact_mod_cast hpC
  have hxC:0<(C:ℝ):=by positivity
  have hxK':(64*(C:ℝ)*(r:ℝ))^2<x:=hKr.trans_lt hxK
  have hs:0≤Real.sqrt x:=Real.sqrt_nonneg _
  have hs2:Real.sqrt x^2=x:=Real.sq_sqrt hx.le
  have hslo:64*(C:ℝ)*r<Real.sqrt x:=by
    by_contra! h
    have hh:=mul_le_mul_of_nonneg_left h hs
    nlinarith
  have hxlarge:1≤Real.sqrt x:=by nlinarith
  have hsmall:4*(r:ℝ)+2*(r:ℝ)*Real.sqrt x+1 < x/(8*C):=by
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<8*C)).mpr
    have h1:4*(r:ℝ)+2*r*Real.sqrt x+1≤7*r*Real.sqrt x:=by nlinarith
    have h2:=mul_le_mul_of_nonneg_right h1 (show 0≤(8:ℝ)*C by positivity)
    have h3:=mul_lt_mul_of_pos_right hslo (show 0<Real.sqrt x by linarith)
    nlinarith
  have hterm:2*(r:ℝ)*K*x/M≤x/(8*C):=by
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<M) (by positivity : (0:ℝ)<8*C)).2
    have h:=mul_le_mul_of_nonneg_right hMK' hx.le
    nlinarith
  have hBr:(B:ℝ)<x/(4*C):=by
    dsimp [B];push_cast
    have h1:2*(g:ℝ)≤2*r*(1+Real.sqrt x):=by nlinarith [mul_le_mul_of_nonneg_left hlog (show 0≤(r:ℝ) by positivity)]
    have he:x/(4*C)=x/(8*C)+x/(8*C):=by ring
    rw [he]
    linarith
  have hden:0<(4*d*p:ℕ):=by positivity
  have hXhigh:(X:ℝ)*((4*d*p:ℕ):ℝ)≤M:=by exact_mod_cast Nat.div_mul_le_self M (4*d*p)
  have hXlow:(M:ℝ)<((X:ℝ)+1)*((4*d*p:ℕ):ℝ):=by
    exact_mod_cast (show M<(X+1)*(4*d*p) from by simpa [X,Nat.mul_comm] using Nat.lt_mul_div_succ M hden)
  have hX':x/(4*p)-1<(X:ℝ):=by
    push_cast at hXlow
    apply (sub_lt_iff_lt_add).2
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<4*p)).2
    dsimp [x]
    apply (div_lt_iff₀ hd').2
    nlinarith
  have hXnon:0≤(X:ℝ):=by positivity
  have hrP:(P.card+1:ℕ)≤r:=hP
  have hrP':((P.card:ℝ)+1)≤r:=by exact_mod_cast hrP
  have hpow:(2:ℝ)^P.card≤2^r:=pow_le_pow_right₀ (by norm_num) (show P.card≤r by omega)
  have hpow':(2:ℝ)^r<x/(16*C):=by
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<16*C)).mpr
    exact (by simpa [mul_assoc,mul_comm,mul_left_comm] using hKe.trans_lt hxK)
  have hunit:1/(r:ℝ)≤x/(16*C):=by
    have hh:(1:ℝ)≤(2:ℝ)^r:=one_le_pow₀ (by norm_num)
    have h1:1/(r:ℝ)≤1:=(div_le_one (by positivity)).mpr hr'
    linarith
  have hXr:(X:ℝ)/r≥x/C-1/r:=by
    have hh:=div_le_div_of_nonneg_left hx.le (show 0<(4*(p:ℝ)*r) by positivity) hCR
    have he:x/(4*p)/r=x/(4*p*r):=by ring
    have hl:=div_lt_div_of_pos_right hX' (show 0<(r:ℝ) by positivity)
    rw [sub_div,he] at hl
    linarith
  have hXr':(X:ℝ)/r≤(X:ℝ)/(P.card+1:ℕ):=by
    push_cast
    exact div_le_div_of_nonneg_left hXnon (by positivity) hrP'
  have hh:(B:ℝ)≤(X:ℝ)/(P.card+1:ℕ)-(2:ℝ)^P.card:=by
    have he:x/C=x/(4*C)+x/(4*C)+x/(4*C)+x/(4*C):=by ring
    have he':x/(4*C)=4*(x/(16*C)):=by ring
    linarith
  refine ⟨B,X,by dsimp [B];omega,?_,by dsimp [B];omega,?_⟩
  · push_cast at hXhigh
    have ha':2*(a:ℝ)<M:=by exact_mod_cast hwide
    exact_mod_cast (show (a:ℝ)+d*p*X<M by nlinarith)
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simpa only [Nat.cast_add,Nat.cast_one] using hh
#print axioms joint_sieved_integer_budget
end Erdos287
