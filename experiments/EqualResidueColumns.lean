import Mathlib.Tactic
namespace Erdos287

/-- Exact cleared-column difference on the complementary grid.
If a watched modulus m divides the difference of cleared weights,
the reciprocal difference is an integer multiple of 1/D. -/
theorem equal_column_grid (u v L m D U V : ℤ)
    (hu : 0<u) (hv : u<v) (hm : 0<m)
    (hL : L=m*D) (hU : u*U=L) (hV : v*V=L)
    (he : m∣U-V) :
    ∃ q : ℤ, D*(v-u)=q*u*v := by
  obtain ⟨q,hq⟩ := he
  refine ⟨q,?_⟩
  have h0 : u*v*(U-V)=L*(v-u) := by
    calc
      u*v*(U-V) = v*(u*U)-u*(v*V) := by ring
      _ = _ := by rw [hU,hV];ring
  rw [hq,hL] at h0
  have hh : m*(D*(v-u)-q*u*v)=0 := by linear_combination -h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by omega))

/-- Distinct sites with equal columns must be separated by a
scale-dependent amount. When D(v-u)<uv the exchange is impossible. -/
theorem equal_column_spacing (u v L m D U V : ℤ)
    (hu : 0<u) (hv : u<v) (hm : 0<m) (hD : 0<D)
    (hL : L=m*D) (hU : u*U=L) (hV : v*V=L)
    (he : m∣U-V) :
    u*v≤D*(v-u) := by
  obtain ⟨q,hq⟩ := equal_column_grid u v L m D U V hu hv hm hL hU hV he
  have hp : 0<D*(v-u) := by positivity
  have hprod : 0<u*v := mul_pos hu (hu.trans hv)
  have hqpos : 0<q := by
    by_contra! hh
    have h := mul_nonpos_of_nonpos_of_nonneg hh hprod.le
    nlinarith only [hq,hp,h]
  have h1 : 1≤q := by omega
  calc
    u*v = 1*(u*v) := by ring
    _≤q*(u*v) := mul_le_mul_of_nonneg_right h1 hprod.le
    _=D*(v-u) := by rw [hq];ring

theorem equal_column_interval_spacing (a M u v L m D U V : ℤ)
    (ha : 0<a) (hau : a≤u) (hv : u<v) (hvM : v≤M)
    (hm : 0<m) (hD : 0<D)
    (hL : L=m*D) (hU : u*U=L) (hV : v*V=L)
    (he : m∣U-V) :
    a*a≤D*(v-u) := by
  have hh := equal_column_spacing u v L m D U V (ha.trans_le hau) hv hm hD hL hU hV he
  exact (mul_le_mul hau (by omega : a≤v) ha.le (by omega : 0≤u)).trans hh

/-- Exact quotient and remainder equality of two positive cleared
columns forces equal denominator sites, hence no nontrivial exchange. -/
theorem quotient_remainder_columns_injective (u v L U V m : ℤ)
    (hL : 0<L) (hU : u*U=L) (hV : v*V=L)
    (hdiv : U/m=V/m) (hmod : U%m=V%m) : u=v := by
  have hu := Int.emod_add_mul_ediv U m
  have hv := Int.emod_add_mul_ediv V m
  rw [hdiv,hmod] at hu
  have hUV : U=V := hu.symm.trans hv
  rw [←hUV] at hV
  have he : (u-v)*U=0 := by linear_combination hU-hV
  have hU0 : U≠0 := by intro h; rw [h,mul_zero] at hU; omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hU0)

#print axioms equal_column_spacing
#print axioms equal_column_interval_spacing
#print axioms quotient_remainder_columns_injective
end Erdos287
