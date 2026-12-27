import EqualResidueColumns
namespace Erdos287

/-- Refined interval bound: reciprocal differences cannot exceed
(M−a)/(aM), so residue-preserving exchanges require D at least
aM/(M−a). Expressed without division for exact integer checking. -/
theorem equal_column_interval_bound (a M u v L m D U V : ℤ)
    (ha : 0<a) (hau : a≤u) (hv : u<v) (hvM : v≤M)
    (hm : 0<m) (hD : 0<D)
    (hL : L=m*D) (hU : u*U=L) (hV : v*V=L)
    (he : m∣U-V) :
    a*M≤D*(M-a) := by
  have h := equal_column_spacing u v L m D U V (ha.trans_le hau) hv hm hD hL hU hV he
  have h1 : a*M*(v-u)≤u*v*(M-a) := by
    have hE : 0≤M*v*(u-a) := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hF : 0≤a*u*(M-v) := mul_nonneg (mul_nonneg ha.le (by omega)) (by omega)
    nlinarith only [hE,hF]
  have h2 := mul_le_mul_of_nonneg_right h (show 0≤M-a by omega)
  have h3 : (a*M-D*(M-a))*(v-u)≤0 := by nlinarith only [h1,h2]
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0<v-u by omega)
  omega

/-- A reduced fraction s/t mixing two integer columns can preserve
an integer carry only when t divides their column difference. -/
theorem reduced_fraction_carry (s t u v K : ℤ)
    (hc : IsCoprime s t)
    (h : s*u+(t-s)*v=t*K) :
    t∣u-v := by
  have hh : t∣s*(u-v) := by
    refine ⟨K-v,?_⟩
    linear_combination h
  exact hc.symm.dvd_of_dvd_mul_left hh

/-- The same denominator must divide every watched carry difference,
including the cleared mass column itself. -/
theorem all_carry_divisors {I : Type*} (s t : ℤ) (u v K : I→ℤ)
    (hc : IsCoprime s t)
    (h : ∀ i,s*u i+(t-s)*v i=t*K i) :
    ∀ i,t∣ u i-v i := by
  intro i
  exact reduced_fraction_carry s t (u i) (v i) (K i) hc (h i)

#print axioms equal_column_interval_bound
#print axioms reduced_fraction_carry
end Erdos287
