import JointLargeScaleBudget
open scoped BigOperators
namespace Erdos287

/-- The explicit real budget supplies a concrete integer reserve
size even after rounding down and reserving interval endpoints.
The scale comparison is stated with x=M/d (a real ratio). -/
theorem joint_integer_reserve_budget (M a d C r K:ℕ)
    (hd:0<d) (hC:0<C) (hr:0<r) (hwide:2*a<M)
    (hK:K=(64*C*r)^2) (hMK:16*r*K*C≤M)
    (hxK:((K:ℕ):ℝ)<(M:ℝ)/d)
    (hlog:Real.logb 2 ((M:ℝ)/d)≤Real.sqrt ((M:ℝ)/d))
    (P:Finset ℕ) (Q:ℕ→ℕ)
    (hP:P.card≤r) (hQ:∀ q∈P,0<Q q ∧ M≤K*Q q)
    (g:ℕ) (hg:(g:ℝ)≤(r:ℝ)*(1+Real.logb 2 ((M:ℝ)/d))) :
    ∃ B:ℕ,0<B ∧ a+d*C*B<M ∧
      (∑ q∈P,2*(M/(d*Q q)+1))+2*g<B := by
  classical
  let x:ℝ:=(M:ℝ)/d
  have hd':(0:ℝ)<d:=by exact_mod_cast hd
  have hC':(1:ℝ)≤C:=by exact_mod_cast hC
  have hr':(1:ℝ)≤r:=by exact_mod_cast hr
  have hM:0<M:=by omega
  have hx:0<x:=by dsimp [x];positivity
  have hKr:(K:ℝ)=(64*(C:ℝ)*(r:ℝ))^2:=by exact_mod_cast hK
  have hMK':16*(r:ℝ)*(K:ℝ)*(C:ℝ)≤M:=by exact_mod_cast hMK
  have hKpos:0<K:=by rw [hK];positivity
  have hx1:1≤x:=by
    have hh:(1:ℝ)≤K:=by exact_mod_cast hKpos
    exact hh.trans hxK.le
  have hlog0:0≤Real.logb 2 x:=Real.logb_nonneg (by norm_num) hx1
  have hh:=joint_real_budget x r C K M hx hr' hC' hKr hMK' hxK hlog0 hlog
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
    have hp':(P.card:ℝ)≤r:=by exact_mod_cast hP
    have hnr:0≤2+2*(K:ℝ)*x/M:=by positivity
    have ht:=mul_le_mul_of_nonneg_right hp' hnr
    calc
      _≤(r:ℝ)*(2+2*(K:ℝ)*x/M):=hsum.trans ht
      _=_:=by ring
  let B:=V+2*g+1
  have hBr:(B:ℝ)<x/(2*C):=by
    dsimp [B]
    push_cast
    linarith
  have hphys:((d:ℝ)*C*B)<M/2:=by
    have heq:(x/(2*C))*((d:ℝ)*C)=M/2:=by dsimp [x];field_simp
    have ht:=mul_lt_mul_of_pos_right hBr (show 0<(d:ℝ)*C by positivity)
    rw [heq] at ht
    nlinarith
  have hwide':2*(a:ℝ)<M:=by exact_mod_cast hwide
  refine ⟨B,by dsimp [B];omega,?_,by dsimp [B,V];omega⟩
  exact_mod_cast (show (a:ℝ)+(d:ℝ)*C*B<M by linarith)
#print axioms joint_integer_reserve_budget
end Erdos287
