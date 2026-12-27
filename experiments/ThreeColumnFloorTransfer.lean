import ThreeColumnDeterminant
namespace Erdos287
/-- Exact floor quotient normalization using integer division:
carry columns are affine in cleared mass up to an error in [0,1). -/
theorem integer_column_floor_error (C D u v q : ℤ)
    (hC : 0<C) (hu : 0<u) (hv : u*v=C) (hq : q=D/u) :
    ∃ e : ℚ,0≤e ∧ e<1 ∧ (q:ℚ)=(D:ℚ)/C*(v:ℚ)-e := by
  let e : ℚ := ((D%u:ℤ):ℚ)/u
  have hm := Int.emod_nonneg D (by omega : u≠0)
  have hl := Int.emod_lt_of_pos D hu
  have hU : (0:ℚ)<u := by exact_mod_cast hu
  have hCc : (0:ℚ)<C := by exact_mod_cast hC
  have hvc : (u:ℚ)*(v:ℚ)=C := by exact_mod_cast hv
  have he := Int.emod_add_mul_ediv D u
  rw [←hq] at he
  have hec : ((D%u:ℤ):ℚ)+(u:ℚ)*(q:ℚ)=D := by exact_mod_cast he
  refine ⟨e,div_nonneg (by exact_mod_cast hm) hU.le,?_,?_⟩
  · exact (div_lt_one hU).mpr (by exact_mod_cast hl)
  · dsimp [e]
    have hv' : (v:ℚ)=(C:ℚ)/u := by
      apply (eq_div_iff hU.ne').mpr
      linarith only [hvc]
    rw [hv']
    field_simp
    linarith only [hec]

/-- The exact floor-carry determinant, expressed in normalized
mass units, is bounded by the difference of endpoint mass columns. -/
theorem three_floor_det_bound (C D a b c x y z : ℤ)
    (hC : 0<C) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : a*x=C) (hy : b*y=C) (hz : c*z=C)
    (hxy : y≤x) (hyz : z≤y) :
    |(x-z)*(D/b-D/c)-(y-z)*(D/a-D/c)|≤x-z := by
  obtain ⟨e,he,he',heu⟩ := integer_column_floor_error C D a x (D/a) hC ha hx rfl
  obtain ⟨f,hf,hf',hfv⟩ := integer_column_floor_error C D b y (D/b) hC hb hy rfl
  obtain ⟨h,hh,hh',hhw⟩ := integer_column_floor_error C D c z (D/c) hC hc hz rfl
  have hr := normalized_three_det_bound (x:ℚ) y z (D/a:ℤ) (D/b:ℤ) (D/c:ℤ) e f h ((D:ℚ)/C)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
    ⟨he,he'.le⟩ ⟨hf,hf'.le⟩ ⟨hh,hh'.le⟩ heu hfv hhw
  exact_mod_cast hr

#print axioms three_floor_det_bound
end Erdos287
