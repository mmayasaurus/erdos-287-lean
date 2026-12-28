import SmallSecondOrderFraction
open scoped BigOperators
namespace Erdos287
theorem cubic_weight_capacity (G:Finset (ℕ×ℕ)) (a M C d R H J F K:ℕ)
    (ha:0<a)(hM:0<M)(hC:0<C)(hd:0<d)(hR:0<R)
    (hratio:M≤C*a)(hF:0<F)(hMF:2*F≤M)(hGc:G.card=M/F)
    (hRcap:2*F*C^4*K≤R)(hdH:d≤H)
    (hG:∀ q∈G,a≤q.1∧q.1+R≤q.2∧q.2+d≤M∧q.2-q.1≤J):
    (∀ q∈G,0≤secondWeight d q∧secondWeight d q≤(2*(H:ℚ)*J*C)/(a:ℚ)^3) ∧
    (K:ℚ)/(a:ℚ)^2≤∑ q∈G,secondWeight d q := by
  have ha0:0<(a:ℚ):=by exact_mod_cast ha
  have hM0:0<(M:ℚ):=by exact_mod_cast hM
  have hratioQ:(M:ℚ)≤(C:ℚ)*a:=by exact_mod_cast hratio
  have hdHq:(d:ℚ)≤H:=by exact_mod_cast hdH
  have hb:∀ q∈G,(R:ℚ)*a/(M:ℚ)^4≤secondWeight d q ∧ secondWeight d q≤(2*(H:ℚ)*J*C)/(a:ℚ)^3:=by
    intro q hq
    obtain ⟨hx,hy,hm,hj⟩:=hG q hq
    let h:=q.2-q.1
    have hh:0<h:=by dsimp [h];omega
    have hhy:q.1+h≤q.2:=by dsimp [h];omega
    have hRh:R≤h:=by dsimp [h];omega
    have hhJ:h≤J:=hj
    obtain ⟨hl,hu⟩:=equal_gap_pair_difference_bounds a M d h q.1 q.2 ha hM hd hh hx hhy hm (by rfl)
    simp only [secondWeight,Nat.cast_add] at ⊢
    constructor
    · apply le_trans _ hl
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1:(R:ℚ)≤(d:ℚ)*h:=by
        have hdq:1≤(d:ℚ):=by exact_mod_cast hd
        have hq:(R:ℚ)≤h:=by exact_mod_cast hRh
        nlinarith [mul_le_mul_of_nonneg_right hdq (show 0≤(h:ℚ) by positivity)]
      exact mul_le_mul_of_nonneg_right h1 ha0.le
    · apply hu.trans
      have hhq:(h:ℚ)≤J:=by exact_mod_cast hhJ
      have h1:2*(d:ℚ)*h≤2*(H:ℚ)*J:=by nlinarith [mul_le_mul hdHq hhq (show 0≤(h:ℚ) by positivity) (show 0≤(H:ℚ) by positivity)]
      have h2:2*(d:ℚ)*h*M≤(2*(H:ℚ)*J*C)*a:=by nlinarith only [mul_le_mul h1 hratioQ hM0.le (show 0≤2*(H:ℚ)*J by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0≤(a:ℚ)^3 by positivity)]
  constructor
  · intro q hq
    exact ⟨(by positivity : 0≤(R:ℚ)*a/(M:ℚ)^4).trans (hb q hq).1,(hb q hq).2⟩
  · have hs:=Finset.sum_le_sum (fun q hq=>(hb q hq).1)
    rw [Finset.sum_const,nsmul_eq_mul] at hs
    apply le_trans _ hs
    have hfloor:M≤2*F*G.card:=by
      rw [hGc]
      have hd:=Nat.div_add_mod M F
      have hm:=Nat.mod_lt M hF
      have he:2*F*(M/F)=2*(F*(M/F)):=by ring
      rw [he];omega
    have hfloorQ:(M:ℚ)≤2*(F:ℚ)*G.card:=by exact_mod_cast hfloor
    have hcQ:2*(F:ℚ)*(C:ℚ)^4*K≤R:=by exact_mod_cast hRcap
    have hc0:0<(C:ℚ):=by exact_mod_cast hC
    have hratio4:(M:ℚ)^4≤((C:ℚ)*a)^4:=by gcongr
    have hratio3:(M:ℚ)^3≤((C:ℚ)*a)^3:=by gcongr
    have h1:(M:ℚ)*(C:ℚ)^4*K≤(G.card:ℚ)*R:=by
      -- multiply the card inequality by C^4 K, then use the R cap
      have h2:=mul_le_mul_of_nonneg_right hfloorQ (show 0≤(C:ℚ)^4*K by positivity)
      have h3:=mul_le_mul_of_nonneg_left hcQ (show 0≤(G.card:ℚ) by positivity)
      nlinarith only [h2,h3]
    have h2:(K:ℚ)*(M:ℚ)^3≤(C:ℚ)^4*K*(a:ℚ)^3:=by
      have hh:=mul_le_mul_of_nonneg_left hratio3 (show 0≤(K:ℚ) by positivity)
      have hC1:1≤(C:ℚ):=by exact_mod_cast hC
      have hp:(C:ℚ)^3≤(C:ℚ)^4:=by nlinarith only [mul_le_mul_of_nonneg_right hC1 (show 0≤(C:ℚ)^3 by positivity)]
      have hp':(K:ℚ)*((C:ℚ)^3*(a:ℚ)^3)≤(K:ℚ)*((C:ℚ)^4*(a:ℚ)^3):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      nlinarith only [hh,hp']
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h3:=mul_le_mul_of_nonneg_right h2 hM0.le
    have h4:=mul_le_mul_of_nonneg_right h1 (show 0≤(a:ℚ)^3 by positivity)
    nlinarith only [h3,h4]
#print axioms cubic_weight_capacity
end Erdos287
