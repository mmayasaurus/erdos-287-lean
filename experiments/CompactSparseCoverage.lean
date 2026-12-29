import CompactSparseAppend
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem sparseMenu_card_lower (F:TopMenuFamily) (p:ℕ)
    (hp:100*F.oldProduct≤p):
    p≤12*F.oldProduct*(F.sparseMenu p).card := by
  let M:=F.oldProduct
  have hM:0<M:=F.oldProduct_pos
  change 100*M≤p at hp
  rw [F.sparseMenu_card]
  change p≤12*M*(p/(3*M)-(p/(6*M)+1))
  have ha:=Nat.mod_add_div p (3*M)
  have hb:=Nat.mod_add_div p (6*M)
  have hma:=Nat.mod_lt p (show 0<3*M by omega)
  have hmb:=Nat.mod_lt p (show 0<6*M by omega)
  have hm: p/(6*M)+1≤p/(3*M) := by
    by_contra! hn
    have h:=Nat.mul_le_mul_left (6*M) (show p/(3*M)≤p/(6*M) by omega)
    have hA : 2*(3*M*(p/(3*M)))≤6*M*(p/(6*M)):=by nlinarith only [h]
    omega
  have hsub: p/(3*M)=p/(6*M)+1+(p/(3*M)-(p/(6*M)+1)):=by omega
  have hmul:=congrArg (fun x:ℕ=>12*M*x) hsub
  have hmul' :4*(3*M*(p/(3*M)))=2*(6*M*(p/(6*M)))+12*M+12*M*(p/(3*M)-(p/(6*M)+1)):=by
    nlinarith only [hmul]
  omega

-- Use an explicit oversized threshold. Let p≥(1000M)^6.
theorem sparse_full (F:TopMenuFamily) (p:ℕ) (hp:p.Prime)
    (hbig:(1000*F.oldProduct)^6≤p):
    ∀ r:ZMod p,∃ T⊆F.sparseMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let M:=F.oldProduct
  let J:=F.sparseMenu p
  let U:=p/(100*M)
  have hM:0<M:=F.oldProduct_pos
  have hm:100*M≤p:=by
    have hh:100*M≤1000*M:=by omega
    have hh2:1000*M≤(1000*M)^6:=by
      calc
        _=(1000*M)^1:=by simp
        _≤_:=Nat.pow_le_pow_right (by positivity) (by decide)
    exact hh.trans (hh2.trans hbig)
  have hJ:=F.sparseMenu_card_lower p hm
  change p≤12*M*J.card at hJ
  have hU1:=Nat.div_mul_le_self p (100*M)
  change U*(100*M)≤p at hU1
  have hU2: p<(U+1)*(100*M):=(Nat.div_lt_iff_lt_mul (by omega:0<100*M)).1 (by omega)
  have hcard:2*(2*U+1)<J.card:=by
    by_contra! h
    have hh:=Nat.mul_le_mul_left (12*M) h
    have h1:1000*M≤p:=by
      have hh2:1000*M≤(1000*M)^6:=by
        calc
          _=(1000*M)^1:=by simp
          _≤_:=Nat.pow_le_pow_right (by positivity) (by decide)
      exact hh2.trans hbig
    nlinarith
  have hpR:(0:ℝ)<p:=by exact_mod_cast hp.pos
  have hMR:(0:ℝ)<M:=by exact_mod_cast hM
  have hM1:(1:ℝ)≤M:=by exact_mod_cast hM
  have hbigR:((1000*(M:ℝ))^6)≤p:=by exact_mod_cast hbig
  have hJR:(p:ℝ)≤12*(M:ℝ)*J.card:=by exact_mod_cast hJ
  have hU1R:(U:ℝ)*(100*(M:ℝ))≤p:=by exact_mod_cast hU1
  have hU2R:(p:ℝ)<((U:ℝ)+1)*(100*(M:ℝ)):=by exact_mod_cast hU2
  have hlog:Real.log (2*(p:ℝ))≤4*Real.sqrt p:=by
    have h:=Real.log_le_rpow_div (show 0≤2*(p:ℝ) by positivity) (show (0:ℝ)<1/2 by norm_num)
    rw [←Real.sqrt_eq_rpow] at h
    have hh:Real.sqrt (2*(p:ℝ))≤2*Real.sqrt p:=by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤p by positivity)]
    linarith
  have hsq: (1000*(M:ℝ))^3≤Real.sqrt p:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    convert hbigR using 1 <;> ring
  have hsqrt:=Real.sq_sqrt (show (0:ℝ)≤p by positivity)
  have hsize:2*Real.log (2*(p:ℝ))≤(J.card:ℝ):=by
    have h0:96*(M:ℝ)≤Real.sqrt p:=by
      have h2:(M:ℝ)≤(M:ℝ)^3:=by
        calc
          _=(M:ℝ)^1:=by simp
          _≤_:=pow_le_pow_right₀ hM1 (by decide)
      have hsq' : 1000000000*(M:ℝ)^3≤Real.sqrt p:=by convert hsq using 1 <;> ring
      linarith
    have h1:=mul_le_mul_of_nonneg_right h0 (Real.sqrt_nonneg p)
    have h2:96*(M:ℝ)*Real.sqrt p≤12*(M:ℝ)*J.card:=by nlinarith
    have h3:8*Real.sqrt p≤J.card:=by
      apply le_of_mul_le_mul_left _ (show 0<12*(M:ℝ) by positivity)
      nlinarith only [h2]
    linarith
  have hlower:(p:ℝ)≤200*(M:ℝ)*(U:ℝ):=by
    have hU0:1≤U:=by
      apply (Nat.le_div_iff_mul_le (show 0<100*M by omega)).2
      omega
    have hU0R:(1:ℝ)≤U:=by exact_mod_cast hU0
    nlinarith
  have henergy:2*Real.log (2*(p:ℝ))*(p:ℝ)^2≤(U:ℝ)^2*J.card:=by
    have h0:3840000*(M:ℝ)^3≤Real.sqrt p:=by
      have hsq' : 1000000000*(M:ℝ)^3≤Real.sqrt p:=by convert hsq using 1 <;> ring
      have hn:0≤(M:ℝ)^3:=by positivity
      linarith
    have hUq:(0:ℝ)≤U:=by positivity
    have hJq:(0:ℝ)≤J.card:=by positivity
    have h1:=mul_le_mul_of_nonneg_left hlower (show (0:ℝ)≤p by positivity)
    have h2:=mul_le_mul_of_nonneg_right hlower (show (0:ℝ)≤200*(M:ℝ)*(U:ℝ) by positivity)
    have h3:(p:ℝ)^2≤40000*(M:ℝ)^2*(U:ℝ)^2:=by nlinarith only [h1,h2]
    have h4:=mul_le_mul_of_nonneg_right hJR (sq_nonneg (U:ℝ))
    have h5: (p:ℝ)^3≤480000*(M:ℝ)^3*(U:ℝ)^2*J.card:=by
      have hh:=mul_le_mul_of_nonneg_right h3 (show (0:ℝ)≤p by positivity)
      have hh2:=mul_le_mul_of_nonneg_left h4 (show (0:ℝ)≤40000*(M:ℝ)^2 by positivity)
      nlinarith only [hh,hh2]
    have h6:=mul_le_mul_of_nonneg_right h0 (Real.sqrt_nonneg p)
    have h7:3840000*(M:ℝ)^3*Real.sqrt p≤p:=by nlinarith only [h6,hsqrt]
    have h8:=mul_le_mul_of_nonneg_right h7 (sq_nonneg (p:ℝ))
    have h9:=mul_le_mul_of_nonneg_right hlog (sq_nonneg (p:ℝ))
    apply (le_of_mul_le_mul_left _ (show 0<480000*(M:ℝ)^3 by positivity))
    have hx:=mul_le_mul_of_nonneg_left h9 (show 0≤960000*(M:ℝ)^3 by positivity)
    nlinarith only [h5,h8,hx]
  intro r
  by_contra! hmiss
  have hc:=inverse_missing_target_card p J U r
    (fun j hj=>by
      have h:=F.sparseMenu_props p hm j hj
      exact h.2.2.2.2)
    hsize henergy hmiss
  omega

#print axioms sparse_full
end Erdos287.FreeLayerLift.TopMenuFamily
