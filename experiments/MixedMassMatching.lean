import MixedBlockArithmetic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- An adjacent substitution bounded away from zero has reciprocal
    mass change ≤1/(a(a+1)). -/
theorem adjacent_reciprocal_change (a u v : ℕ)
    (ha:0<a) (hu:a≤u) (hv:a≤v) (h:adjacentSites u v) :
    |(1:ℚ)/v-1/u|≤1/((a:ℚ)*(a+1)) := by
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have helper (n : ℕ) (hn:a≤n) :
      |(1:ℚ)/(n+1)-1/n|≤1/((a:ℚ)*(a+1)) := by
    have hn' : (0:ℚ)<n := by exact_mod_cast ha.trans_le hn
    have hn1 : (0:ℚ)<(n:ℚ)+1 := by linarith
    have he : (1:ℚ)/(n+1)-1/n= -(1/((n:ℚ)*(n+1))) := by
      field_simp
      ring
    rw [he,abs_neg,abs_of_nonneg (by positivity)]
    have hmul : (a:ℚ)*(a+1)≤(n:ℚ)*(n+1) := by
      have hh : (a:ℚ)≤n := by exact_mod_cast hn
      exact mul_le_mul hh (by linarith) (by positivity) hn'.le
    exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).2 hmul
  rcases h with he|he
  · subst v
    simpa using helper u hu
  · subst u
    rw [abs_sub_comm]
    simpa using helper v hv

/-- A bijection pairing every removed site to an adjacent restored
    site bounds the total mass change by number of pairs / a(a+1). -/
theorem matched_mass_change_bound (R A : Finset ℕ) (f : ℕ→ℕ) (a : ℕ)
    (ha:0<a) (hR:∀ n∈R,a≤n) (hA:∀ n∈A,a≤n)
    (himg:R.image f=A) (hinj:Set.InjOn f (↑R:Set ℕ))
    (hadj:∀ n∈R,adjacentSites n (f n)) :
    |(∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)|≤
      (R.card:ℚ)/((a:ℚ)*(a+1)) := by
  classical
  rw [←himg,Finset.sum_image hinj,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n∈R,|(1:ℚ)/(f n)-1/n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n∈R,1/((a:ℚ)*(a+1)) := Finset.sum_le_sum (fun n hn=>
      adjacent_reciprocal_change a n (f n) ha (hR n hn)
        (hA _ (himg ▸ Finset.mem_image.mpr ⟨n,hn,rfl⟩)) (hadj n hn))
    _ = _ := by simp [div_eq_mul_inv]

/-- A mass difference on the integer grid 1/L is exactly zero when
    the matched-change upper bound falls below one quantum. -/
theorem matched_grid_neutral (R A : Finset ℕ) (f : ℕ→ℕ) (a L : ℕ)
    (ha:0<a) (hL:0<L)
    (hR:∀ n∈R,a≤n) (hA:∀ n∈A,a≤n)
    (himg:R.image f=A) (hinj:Set.InjOn f (↑R:Set ℕ))
    (hadj:∀ n∈R,adjacentSites n (f n))
    (hgrid:∃ k:ℤ,(L:ℚ)*((∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n))=k)
    (hsmall:R.card*L<a*(a+1)) :
    (∑ n∈A,(1:ℚ)/n)=(∑ n∈R,(1:ℚ)/n) := by
  let x := (∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)
  obtain ⟨k,hk⟩ := hgrid
  change (L:ℚ)*x=k at hk
  have hbound : |x|≤(R.card:ℚ)/((a:ℚ)*(a+1)) :=
    matched_mass_change_bound R A f a ha hR hA himg hinj hadj
  have hL' : (0:ℚ)<L := by exact_mod_cast hL
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have ha1 : (0:ℚ)<(a:ℚ)*(a+1) := by positivity
  have hsmallq : (R.card:ℚ)*(L:ℚ)<(a:ℚ)*(a+1) := by exact_mod_cast hsmall
  have hq : (R.card:ℚ)/((a:ℚ)*(a+1))<1/(L:ℚ) :=
    (div_lt_div_iff₀ ha1 hL').mpr (by simpa using hsmallq)
  have hx : |x|<1/(L:ℚ) := hbound.trans_lt hq
  have hmul := mul_lt_mul_of_pos_left hx hL'
  have hkm : |(k:ℚ)|=(L:ℚ)*|x| := by rw [←hk,abs_mul,abs_of_pos hL']
  have h1 : |(k:ℚ)|<1 := by
    rw [hkm]
    have he : (L:ℚ)*(1/(L:ℚ))=1 := by field_simp
    rwa [he] at hmul
  have hk0 : k=0 := by
    have hlow := (abs_lt.mp h1).1
    have hhigh := (abs_lt.mp h1).2
    have hlow' : (-1:ℤ)<k := by exact_mod_cast hlow
    have hhigh' : k<1 := by exact_mod_cast hhigh
    omega
  rw [hk0,Int.cast_zero] at hk
  have hx0 := (mul_eq_zero.mp hk).resolve_left hL'.ne'
  exact sub_eq_zero.mp hx0

#print axioms adjacent_reciprocal_change
#print axioms matched_mass_change_bound
#print axioms matched_grid_neutral
end Erdos287
