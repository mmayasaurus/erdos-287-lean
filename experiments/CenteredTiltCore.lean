import WeightedMinorArcBridge
open scoped BigOperators
namespace Erdos287

/-- Center at the mean of a Bernoulli contribution before taking the product. -/
noncomputable def centeredTilt (u t:ℝ):ℂ :=
  (1-(u:ℂ))*Complex.exp (((-u*t:ℝ):ℂ)*Complex.I) +
  (u:ℂ)*Complex.exp ((((1-u)*t:ℝ):ℂ)*Complex.I)

theorem centered_tilt_components (u t:ℝ) :
    (centeredTilt u t).re=(1-u)*Real.cos (-u*t)+u*Real.cos ((1-u)*t) ∧
    (centeredTilt u t).im=(1-u)*Real.sin (-u*t)+u*Real.sin ((1-u)*t) := by
  unfold centeredTilt
  constructor <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]

/-- Linear sine contributions cancel exactly after centering. -/
theorem centered_tilt_im_bound (u t:ℝ) (hu:0≤u) (hu':u≤1) :
    |(centeredTilt u t).im|≤|t|^3/6 := by
  rw [(centered_tilt_components u t).2]
  have he:(1-u)*Real.sin (-u*t)+u*Real.sin ((1-u)*t)=
    (1-u)*(Real.sin (-u*t)-(-u*t))+u*(Real.sin ((1-u)*t)-(1-u)*t):=by ring
  rw [he]
  have h1:=Real.abs_sub_sin_le (-u*t)
  have h2:=Real.abs_sub_sin_le ((1-u)*t)
  rw [abs_sub_comm] at h1 h2
  have ht1:|-u*t|≤|t|:=by
    rw [abs_mul,abs_neg,abs_of_nonneg hu]
    exact mul_le_of_le_one_left (abs_nonneg _) hu'
  have ht2:|(1-u)*t|≤|t|:=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu')]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  calc
    _≤|(1-u)*(Real.sin (-u*t)-(-u*t))|+|u*(Real.sin ((1-u)*t)-(1-u)*t)|:=abs_add_le _ _
    _=(1-u)*|Real.sin (-u*t)-(-u*t)|+u*|Real.sin ((1-u)*t)-(1-u)*t|:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu'),abs_of_nonneg hu]
    _≤(1-u)*(|t|^3/6)+u*(|t|^3/6):=by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu')
        exact h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht1 3) (by norm_num))
      · apply mul_le_mul_of_nonneg_left _ hu
        exact h2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht2 3) (by norm_num))
    _=_:=by ring

theorem centered_tilt_re_bound (u t:ℝ) (hu:0≤u) (hu':u≤1) (ht:|t|≤1) :
    (1:ℝ)/2≤(centeredTilt u t).re := by
  rw [(centered_tilt_components u t).1]
  have h1:=Real.one_sub_sq_div_two_le_cos (x := -u*t)
  have h2:=Real.one_sub_sq_div_two_le_cos (x := (1-u)*t)
  have ht1:|-u*t|≤1:=by rw [abs_mul,abs_neg,abs_of_nonneg hu];nlinarith [mul_le_mul_of_nonneg_left ht hu]
  have ht2:|(1-u)*t|≤1:=by rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu')];nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu')]
  have h1':(1:ℝ)/2≤Real.cos (-u*t):=by
    have hh : (-u*t)^2≤(1:ℝ)^2:=sq_le_sq.mpr (by simpa using ht1)
    nlinarith
  have h2':(1:ℝ)/2≤Real.cos ((1-u)*t):=by
    have hh : ((1-u)*t)^2≤(1:ℝ)^2:=sq_le_sq.mpr (by simpa using ht2)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1' (sub_nonneg.mpr hu'),mul_le_mul_of_nonneg_left h2' hu]

/-- Perturbation estimate with multiplicative scaling: no division by
a potentially tiny product of positive real parts. -/
theorem near_one_product (J:Finset ℕ) (z:ℕ→ℂ) (e:ℕ→ℝ)
    (he:∀ j∈J,0≤e j∧‖z j-1‖≤e j):
    ‖(∏ j∈J,z j)-1‖≤Real.exp (∑ j∈J,e j)-1 := by
  classical
  induction J using Finset.induction_on with
  | empty=>simp
  | @insert j J hj ih =>
    have hjb:=he j (Finset.mem_insert_self _ _)
    have hJ:=ih (fun i hi=>he i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj,Finset.sum_insert hj,Real.exp_add]
    let P:=∏ i∈J,z i
    have hnorm:‖z j‖≤Real.exp (e j):=by
      have ht:=norm_add_le (z j-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at ht
      linarith [Real.add_one_le_exp (e j),hjb.2]
    have heq:z j*P-1=z j*(P-1)+(z j-1):=by ring
    change ‖z j*P-1‖≤_
    rw [heq]
    have ha:0≤Real.exp (∑ i∈J,e i)-1:=by
      exact sub_nonneg.mpr (Real.one_le_exp (Finset.sum_nonneg fun i hi=>(he i (Finset.mem_insert_of_mem hi)).1))
    calc
      _≤‖z j*(P-1)‖+‖z j-1‖:=norm_add_le _ _
      _=‖z j‖*‖P-1‖+‖z j-1‖:=by rw [norm_mul]
      _≤Real.exp (e j)*(Real.exp (∑ i∈J,e i)-1)+e j:=
        add_le_add (mul_le_mul hnorm hJ (norm_nonneg _) (Real.exp_pos _).le) hjb.2
      _≤_:=by nlinarith [Real.add_one_le_exp (e j)]

/-- A cubic budget ensures the centered product has positive real part. -/
theorem centered_tilt_product_positive (J:Finset ℕ) (u t:ℕ→ℝ)
    (hu:∀ j∈J,0≤u j∧u j≤1) (ht:∀ j∈J,|t j|≤1)
    (hc:∑ j∈J,|t j|^3/3<Real.log 2):
    0<(∏ j∈J,centeredTilt (u j) (t j)).re := by
  classical
  let z:=fun j=>centeredTilt (u j) (t j)
  let r:=fun j=>(z j).re
  have hr:∀ j∈J,(1:ℝ)/2≤r j:=fun j hj=>centered_tilt_re_bound (u j) (t j) (hu j hj).1 (hu j hj).2 (ht j hj)
  let v:=fun j=>z j/(r j:ℂ)
  have hv:∀ j∈J,‖v j-1‖≤|t j|^3/3:=by
    intro j hj
    have hr0:0<r j:=by linarith [hr j hj]
    have hrc:(r j:ℂ)≠0:=by exact_mod_cast hr0.ne'
    have he:v j-1=(z j-(r j:ℂ))/(r j:ℂ):=by dsimp [v];field_simp
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    have hn:‖z j-(r j:ℂ)‖=|(z j).im|:=by
      have he':z j-(r j:ℂ)=((z j).im:ℂ)*Complex.I:=by
        apply Complex.ext <;> simp [r]
      rw [he',norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [hn]
    apply (div_le_iff₀ hr0).2
    have hbound:=centered_tilt_im_bound (u j) (t j) (hu j hj).1 (hu j hj).2
    change |(z j).im|≤_ at hbound
    nlinarith [mul_le_mul_of_nonneg_left (hr j hj) (show 0≤|t j|^3/3 by positivity)]
  have hh:=near_one_product J v (fun j=>|t j|^3/3) (fun j hj=>⟨by positivity,hv j hj⟩)
  have hb:Real.exp (∑ j∈J,|t j|^3/3)<2:=by
    have :=Real.exp_lt_exp.mpr hc
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at this
  have hreal:=Complex.abs_re_le_norm ((∏ j∈J,v j)-1)
  simp only [Complex.sub_re,Complex.one_re] at hreal
  have hp:0<(∏ j∈J,v j).re:=by
    linarith [neg_le_abs ((∏ j∈J,v j).re-1)]
  have he:(∏ j∈J,z j)=(∏ j∈J,(r j:ℂ))*(∏ j∈J,v j):=by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hr0:0<r j:=by linarith [hr j hj]
    have hrc:(r j:ℂ)≠0:=by exact_mod_cast hr0.ne'
    dsimp [v]
    field_simp
  change 0<(∏ j∈J,z j).re
  rw [he,←Complex.ofReal_prod,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (Finset.prod_pos fun j hj=>by linarith [hr j hj]) hp
#print axioms centered_tilt_im_bound
#print axioms centered_tilt_product_positive
end Erdos287
