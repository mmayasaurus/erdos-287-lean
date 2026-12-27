import TiltedMajorTail
open scoped BigOperators
namespace Erdos287

theorem constant_tilt_mean (J:Finset ℕ) (w:ℕ→ℕ) (k:ℕ) (δ:ℝ)
    (hP:0<∑ j∈J,(w j:ℝ)) (hδ:0≤δ) (hd:δ≤1/2)
    (hl:δ*(∑ j∈J,(w j:ℝ))≤k)
    (hh:(k:ℝ)≤(1-δ)*(∑ j∈J,(w j:ℝ))):
    ∃ u:ℕ→ℝ,(∑ j∈J,u j*(w j:ℝ))=k ∧
      (∀ j∈J,0≤u j∧u j≤1∧δ*(1-δ)≤u j*(1-u j)) := by
  let z:ℝ:=k/(∑ j∈J,(w j:ℝ))
  have hzl:δ≤z:=(le_div_iff₀ hP).2 hl
  have hzr:z≤1-δ:=(div_le_iff₀ hP).2 hh
  refine ⟨fun _=>z,?_,fun j hj=>⟨by linarith,by linarith,?_⟩⟩
  · rw [←Finset.mul_sum]
    dsimp [z]
    field_simp
  · nlinarith [mul_nonneg (sub_nonneg.mpr hzl) (sub_nonneg.mpr hzr)]

/-- If all denominators lie in one wide interval and the centered
angle is small enough, the cubic budget follows from the count. -/
theorem reciprocal_core_budget (Q X:ℕ) (J:Finset ℕ) (h:ℤ)
    (hX:0<X) (hQ:0<Q)
    (hd:∀ j∈J,X≤j∧j∣Q)
    (hs:2*Real.pi*|(h:ℝ)|/(X:ℝ)≤1)
    (hc:(J.card:ℝ)*(2*Real.pi*|(h:ℝ)|/(X:ℝ))^3/3<Real.log 2):
    (∀ j∈J,|2*Real.pi*(h:ℝ)*((Q/j:ℕ):ℝ)/Q|≤1) ∧
    (∑ j∈J,|2*Real.pi*(h:ℝ)*((Q/j:ℕ):ℝ)/Q|^3/3<Real.log 2) := by
  have hXr:(0:ℝ)<X:=by exact_mod_cast hX
  have hQr:(0:ℝ)<Q:=by exact_mod_cast hQ
  have hb:∀ j∈J,|2*Real.pi*(h:ℝ)*((Q/j:ℕ):ℝ)/Q|≤2*Real.pi*|(h:ℝ)|/(X:ℝ):=by
    intro j hj
    obtain ⟨hXj,hD⟩:=hd j hj
    have hj0:(0:ℝ)<j:=by exact_mod_cast hX.trans_le hXj
    have he:((Q/j:ℕ):ℝ)*j=Q:=by exact_mod_cast Nat.div_mul_cancel hD
    have he':2*Real.pi*(h:ℝ)*((Q/j:ℕ):ℝ)/Q=2*Real.pi*(h:ℝ)/j:=by
      field_simp
      linear_combination (h:ℝ)*he
    rw [he',abs_div,abs_mul,abs_of_nonneg (show 0≤2*Real.pi by positivity),abs_of_pos hj0]
    apply div_le_div_of_nonneg_left (by positivity) hXr
    exact_mod_cast hXj
  refine ⟨fun j hj=>(hb j hj).trans hs,?_⟩
  apply lt_of_le_of_lt _ hc
  calc
    _≤∑ _j∈J,(2*Real.pi*|(h:ℝ)|/(X:ℝ))^3/3:=by
      apply Finset.sum_le_sum
      intro j hj
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb j hj) 3) (by norm_num)
    _=_:=by simp;ring

/-- Major-shell lower energy uses every surviving denominator.
A real representative in [-1/2,1/2] can be supplied directly;
here the physical-scale assumptions are explicit. -/
theorem reciprocal_shell_energy (Q X Y:ℕ) [NeZero Q] (J:Finset ℕ) (u:ℕ→ℝ)
    (h:ℤ) (δ:ℝ) (hd:0≤δ) (hY:0<Y)
    (hu:∀ j∈J,δ≤u j*(1-u j))
    (hsite:∀ j∈J,X≤j∧j≤Y∧0<j∧j∣Q)
    (hrep:∀ j∈J,((h:ZMod Q)*(↑(Q/j:ℕ):ZMod Q)).valMinAbs=(h*(Q/j:ℕ):ℤ)):
    δ*(J.card:ℝ)*((h:ℝ)/Y)^2 ≤
      ∑ j∈J,u j*(1-u j)*((((h:ZMod Q)*(↑(Q/j:ℕ):ZMod Q)).valMinAbs:ℝ)/Q)^2 := by
  have hQ:(0:ℝ)<Q:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hYr:(0:ℝ)<Y:=by exact_mod_cast hY
  calc
    _=∑ _j∈J,δ*((h:ℝ)/Y)^2:=by simp;ring
    _≤_:=by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨_,hjY,hj0,hjD⟩:=hsite j hj
      have hjr:(0:ℝ)<j:=by exact_mod_cast hj0
      rw [hrep j hj]
      push_cast
      change δ*((h:ℝ)/Y)^2≤u j*(1-u j)*((h:ℝ)*((Q/j:ℕ):ℝ)/Q)^2
      have he:((Q/j:ℕ):ℝ)*j=Q:=by exact_mod_cast Nat.div_mul_cancel hjD
      have he': (h:ℝ)*((Q/j:ℕ):ℝ)/Q=(h:ℝ)/j:=by
        field_simp
        linear_combination (h:ℝ)*he
      rw [he']
      have hle:|(h:ℝ)/Y|≤|(h:ℝ)/j|:=by
        rw [abs_div,abs_div,abs_of_pos hYr,abs_of_pos hjr]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hjr (by exact_mod_cast hjY)
      exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hle) hd).trans
        (mul_le_mul_of_nonneg_right (hu j hj) (sq_nonneg _))
#print axioms constant_tilt_mean
#print axioms reciprocal_core_budget
#print axioms reciprocal_shell_energy
end Erdos287
