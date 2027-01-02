import CompactPengSmallPrimeCutoff
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The actual small-joint real normalization coefficient from Peng's
SmallJointFiniteMoment.lean, with the finite frozen/product factors explicit. -/
noncomputable def compactJointNormalization (n k D:ℕ) (x F P:ℝ) : ℝ :=
  ((compactPreSieveModulus (2^(2*k^6)) D).totient:ℝ)*F^n*(Real.log x)^n/P

/-- The product and totient arithmetic imply the normalization budget
used by the small-joint rounding theorem. The Mertens estimate itself
is kept explicit, as is the frozen product's positivity. -/
theorem compact_peng_joint_normalization (k n D:ℕ) (x F P:ℝ)
    (hk:26≤k) (hn:n≤k) (hD:0<D)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hF0:0<F) (hF1:F≤1) (hP0:0<P)
    (hP:P⁻¹≤6*Real.log (compactRhoCutoff x:ℝ)) :
    0<compactJointNormalization n k D x F P ∧
    compactJointNormalization n k D x F P≤
      (compactPreSieveModulus (2^(2*k^6)) D:ℝ)*(Real.log x)^(k+5) := by
  let W:=compactPreSieveModulus (2^(2*k^6)) D
  have hW0:0<W:=compact_preSieve_pos _ _
  have hphi0:0<(W.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hW0
  have hphi:(W.totient:ℝ)≤W:=by exact_mod_cast Nat.totient_le W
  have hv1:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans
    (compact_peng_log_ge_thousand k x (by omega) hx)
  have hv0:0<Real.log x:=by linarith only [hv1]
  have hf:F^n≤1:=pow_le_one₀ hF0.le hF1
  have hv:(Real.log x)^n≤(Real.log x)^k:=pow_le_pow_right₀ hv1 hn
  have hp: P⁻¹≤(Real.log x)^5:=(compact_peng_small_product_payment k x P⁻¹ hk hx hP).2
  refine ⟨?_,?_⟩
  · change 0<(W.totient:ℝ)*F^n*(Real.log x)^n/P
    positivity
  · change (W.totient:ℝ)*F^n*(Real.log x)^n/P≤(W:ℝ)*(Real.log x)^(k+5)
    rw [div_eq_mul_inv,pow_add]
    calc
      _≤(W:ℝ)*1*(Real.log x)^k*(Real.log x)^5:=by
        exact mul_le_mul (mul_le_mul (mul_le_mul hphi hf (pow_nonneg hF0.le _) (Nat.cast_nonneg _)) hv
          (pow_nonneg hv0.le _) (by positivity)) hp (inv_nonneg.mpr hP0.le) (by positivity)
      _=_:=by ring

/-- All small-joint normalization and arithmetic errors now fit the
count-moment sandwich, given the explicitly stated analytic moment input. -/
theorem compact_peng_small_joint_count_transfer (k n D:ℕ) (x F P L I S M C:ℝ)
    (hk:10^6≤k) (hn:n≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hF0:0<F) (hF1:F≤1) (hP0:0<P)
    (hP:P⁻¹≤6*Real.log (compactRhoCutoff x:ℝ))
    (hL:x/1000≤L) (hI:1/(k:ℝ)^(4*k)≤I)
    (hround:|S-L*M|≤x^(98/100:ℝ))
    (hmain:|compactJointNormalization n k D x F P*M-I|≤I/10000000000)
    (hlogs:Real.log x*C≤S ∧ S≤(1+1/100000000:ℝ)*Real.log x*C) :
    let ref:=L*I/(compactJointNormalization n k D x F P*Real.log x)
    0<ref ∧ (1-1/100000:ℝ)*ref≤C ∧ C≤(1+1/100000:ℝ)*ref := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hv0:0<Real.log x:=Real.log_pos (by linarith only [compact_peng_inner_ge k x (by omega) hx])
  have hL0:0<L:=by linarith only [hx0,hL]
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hI0:0<I:=(by positivity:0<1/(k:ℝ)^(4*k)).trans_le hI
  obtain ⟨hZ0,hZb⟩:=compact_peng_joint_normalization k n D x F P (by omega) hn hD hx hF0 hF1 hP0 hP
  have he:=compact_peng_small_joint_normalized k D x L I (compactJointNormalization n k D x F P) S M
    hk hD hDb hx hL hZ0 hZb hI hround hmain
  exact compact_peng_moment_sandwich _ _ _ _ _ _ hZ0 hv0 hL0 hI0 he hlogs
#print axioms compact_peng_joint_normalization
#print axioms compact_peng_small_joint_count_transfer
end Erdos287.CompactPole
