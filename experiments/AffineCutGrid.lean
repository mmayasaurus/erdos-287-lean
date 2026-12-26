import SharedGridFamilyPeeling
open scoped BigOperators
namespace Erdos287

/-- A rational on a denominator grid has an integer numerator on
    that grid. -/
theorem rational_grid_integer (x:ℚ) (C:ℕ) (hC:0<C) (hx:x.den∣C) :
    ∃ t:ℤ,x=(t:ℚ)/C := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨x.num*k,?_⟩
  have hn : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  have hC' : (C:ℚ)≠0 := by positivity
  apply (eq_div_iff hC').2
  calc
    x*(C:ℚ)=x*((x.den:ℚ)*k) := by rw [hk,Nat.cast_mul]
    _=x*(x.den:ℚ)*k := by ring
    _=(x.num:ℚ)*k := by
      have h := (div_eq_iff hn).mp (Rat.num_div_den x)
      rw [←h]
    _=_ := by push_cast; ring

/-- The numerator of a two-grid target fixes the congruence class
    of the scaled partial mass. -/
theorem affine_cut_congruence (g c d:ℕ) (x T:ℚ) (n:ℤ)
    (hg:0<g) (hc:0<c) (hd:0<d)
    (hX:x.den∣g*c) (hY:(T-x).den∣g*d)
    (hT:T=(n:ℚ)/((g:ℚ)*c*d)) :
    ∃ t:ℤ,x=(t:ℚ)/((g:ℚ)*c) ∧ (c:ℤ)∣n-(d:ℤ)*t := by
  obtain ⟨t,ht⟩ := rational_grid_integer x (g*c) (by positivity) hX
  obtain ⟨u,hu⟩ := rational_grid_integer (T-x) (g*d) (by positivity) hY
  push_cast at ht hu
  refine ⟨t,ht,u,?_⟩
  have h : (n:ℚ)=(d:ℚ)*t+(c:ℚ)*u := by
    rw [hT,ht] at hu
    field_simp at hu
    nlinarith
  exact_mod_cast (show (n:ℚ)-(d:ℚ)*t=(c:ℚ)*u by linarith)

/-- Once a residue is found, coprimality turns all possible cut
    numerators into an affine lattice of integer stride c. -/
theorem affine_cut_lattice (c d:ℕ) (n t r:ℤ)
    (hc:c.Coprime d)
    (ht:(c:ℤ)∣n-(d:ℤ)*t)
    (hr:(c:ℤ)∣n-(d:ℤ)*r) :
    (c:ℤ)∣t-r := by
  have h := dvd_sub hr ht
  have he : n-(d:ℤ)*r-(n-(d:ℤ)*t)=(d:ℤ)*(t-r) := by ring
  rw [he] at h
  have hc' : IsCoprime (c:ℤ) (d:ℤ) := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hc)
  exact hc'.dvd_of_dvd_mul_left h

/-- Two feasible cut masses in an interval shorter than the
    reciprocal shared-grid spacing must be identical. -/
theorem affine_cut_unique (g c d:ℕ) (n:ℤ) (x y T lo hi:ℚ)
    (hg:0<g) (hc:0<c) (hd:0<d) (hcop:c.Coprime d)
    (hx:x.den∣g*c) (hx':(T-x).den∣g*d)
    (hy:y.den∣g*c) (hy':(T-y).den∣g*d)
    (hT:T=(n:ℚ)/((g:ℚ)*c*d))
    (hxl:lo≤x) (hxh:x≤hi) (hyl:lo≤y) (hyh:y≤hi)
    (hwidth:hi-lo<1/(g:ℚ)) : x=y := by
  obtain ⟨t,ht,hdt⟩ := affine_cut_congruence g c d x T n hg hc hd hx hx' hT
  obtain ⟨r,hr,hdr⟩ := affine_cut_congruence g c d y T n hg hc hd hy hy' hT
  obtain ⟨z,hz⟩ := affine_cut_lattice c d n t r hcop hdt hdr
  have he : x-y=(z:ℚ)/g := by
    rw [ht,hr,←sub_div]
    have h : (t:ℚ)-(r:ℚ)=(c:ℚ)*z := by exact_mod_cast hz
    rw [h]
    field_simp
  have habs : |(z:ℚ)/g|<1/(g:ℚ) := by
    rw [←he,abs_lt]
    constructor <;> linarith
  rw [abs_div,abs_of_nonneg (show (0:ℚ)≤g by positivity)] at habs
  have hzabs : |(z:ℚ)|<1 := (div_lt_div_iff_of_pos_right (by positivity)).mp habs
  have hzi : |z|<1 := by exact_mod_cast hzabs
  have hz0 : z=0 := by
    rw [abs_lt] at hzi
    omega
  rw [hz0,Int.cast_zero,zero_div] at he
  exact sub_eq_zero.mp he

#print axioms rational_grid_integer
#print axioms affine_cut_congruence
#print axioms affine_cut_lattice
#print axioms affine_cut_unique
end Erdos287
