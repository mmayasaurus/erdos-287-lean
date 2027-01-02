import CompactPengCollisionProduct
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem compact_prime_abs_factor_le (k p:ℕ) (hp:p.Prime):
    1+3*(k:ℝ)/((p:ℝ)-1)≤(1-1/(p:ℝ))⁻¹^(3*k):=by
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  have ha:0≤1/((p:ℝ)-1):=div_nonneg (by norm_num) (by linarith)
  have H:1+3*(k:ℝ)/((p:ℝ)-1)≤(1+1/((p:ℝ)-1))^(3*k):=by
    have h:=one_add_mul_le_pow (show -2≤1/((p:ℝ)-1) by linarith) (3*k)
    push_cast at h
    convert h using 1 <;> ring
  have he:1+1/((p:ℝ)-1)=(1-1/(p:ℝ))⁻¹:=by field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith];ring
  rwa [he] at H

theorem compact_prime_abs_product_le {k W:ℕ} (P:Finset (OutsidePrime W)) (N:ℝ)
    (hN:2≤N) (hlog:80≤log N) (hP:∀ p∈P,(p:ℝ)≤N):
    ∏ p∈P,(1+3*(k:ℝ)/((p:ℝ)-1))≤(6*log N)^(3*k):=by
  classical
  let Q:=P.image (fun p:OutsidePrime W=>(p:ℕ))
  have hsub:Q⊆(Ioc 0 ⌊N⌋₊).filter Nat.Prime:=by
    intro p hp
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨r.property.1.pos,Nat.le_floor (hP r hr)⟩,r.property.1⟩
  have hp0:∀ p∈(Ioc 0 ⌊N⌋₊).filter Nat.Prime,0<1-1/(p:ℝ):=by
    intro p hp
    have h2:(2:ℝ)≤p:=by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith :0<(p:ℝ))).mpr (by linarith))
  have hprod:primeProduct N≤∏ p∈Q, (1-1/(p:ℝ)):=by
    unfold primeProduct
    apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    · intro p hp;exact (hp0 p hp).le
    · intro p hp _
      have h2:0≤(1:ℝ)/p:=by positivity
      linarith
  have hprod0:0<∏ p∈Q,(1-1/(p:ℝ)):=prod_pos (fun p hp=>hp0 p (hsub hp))
  have hfull0:=primeProduct_pos (show 1<N by linarith)
  have hM: (primeProduct N)⁻¹≤6*log N:=by
    have hM := (abs_le.mp (normalized_primeProduct_error hN (by linarith))).1
    have hfrac:40/log N≤1/2:=(div_le_iff₀ (by linarith:0<log N)).mpr (by linarith)
    have he:exp eulerMascheroniConstant≤3:=
      ((exp_le_exp.mpr (eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num))).trans exp_one_lt_three.le)
    have hm:=mul_le_mul_of_nonneg_right he (mul_nonneg (by linarith:0≤log N) hfull0.le)
    rw [←one_div]
    apply (div_le_iff₀ hfull0).mpr
    nlinarith
  calc
    _≤∏ p∈P,((1-1/(p:ℝ))⁻¹)^(3*k):=Finset.prod_le_prod₀
      (fun p hp=>by
        have h2:(2:ℝ)≤p:=by exact_mod_cast p.property.1.two_le
        exact add_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith)))
      (fun p _=>compact_prime_abs_factor_le k p p.property.1)
    _=(∏ p∈Q,(1-1/(p:ℝ)))⁻¹^(3*k):=by
      rw [Finset.prod_pow,Finset.prod_inv_distrib]
      unfold Q
      rw [Finset.prod_image (fun a _ b _ h=>Subtype.ext h)]
    _≤(6*log N)^(3*k):=pow_le_pow_left₀ (inv_nonneg.mpr hprod0.le)
      (((inv_le_inv₀ hprod0 hfull0).mpr hprod).trans hM) _
#print axioms compact_prime_abs_factor_le
#print axioms compact_prime_abs_product_le
end
end Erdos287.CompactPole
