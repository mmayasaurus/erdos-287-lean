import MixedMassMatching
open scoped BigOperators
namespace Erdos287

/-- Mass bound for two arbitrary positive sites in the interval,
    useful for unmatched residual pairs. -/
theorem interval_reciprocal_change (a b u v : ℕ)
    (ha:0<a) (hu:a≤u ∧ u≤b) (hv:a≤v ∧ v≤b) :
    |(1:ℚ)/v-1/u|≤1/(a:ℚ)-1/(b:ℚ) := by
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hu' : (0:ℚ)<u := by exact_mod_cast ha.trans_le hu.1
  have hv' : (0:ℚ)<v := by exact_mod_cast ha.trans_le hv.1
  have hb' : (0:ℚ)<b := hu'.trans_le (by exact_mod_cast hu.2)
  have lu : (1:ℚ)/b≤1/u := (div_le_div_iff_of_pos_left (by norm_num) hb' hu').2 (by exact_mod_cast hu.2)
  have lv : (1:ℚ)/b≤1/v := (div_le_div_iff_of_pos_left (by norm_num) hb' hv').2 (by exact_mod_cast hv.2)
  have uu : (1:ℚ)/u≤1/a := (div_le_div_iff_of_pos_left (by norm_num) hu' ha').2 (by exact_mod_cast hu.1)
  have uv : (1:ℚ)/v≤1/a := (div_le_div_iff_of_pos_left (by norm_num) hv' ha').2 (by exact_mod_cast hv.1)
  rw [abs_le]
  constructor <;> linarith

/-- Given matched adjacent pairs and matched but distant residual
    pairs, the reciprocal change is bounded by the precise number
    of each type. It is one uniform formula for matching deficiency. -/
theorem deficient_matching_bound (R A C : Finset ℕ) (f : ℕ→ℕ)
    (a b:ℕ) (ha:0<a)
    (hR:∀ n∈R,a≤n ∧ n≤b) (hA:∀ n∈A,a≤n ∧ n≤b)
    (himg:R.image f=A) (hinj:Set.InjOn f (↑R:Set ℕ))
    (hC:C⊆R) (hadj:∀ n∈C,adjacentSites n (f n)) :
    |(∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)|≤
       (C.card:ℚ)/((a:ℚ)*(a+1))+
       ((R\C).card:ℚ)*(1/(a:ℚ)-1/(b:ℚ)) := by
  classical
  let w : ℕ→ℚ := fun n=>(1:ℚ)/(f n)-1/n
  have hfa (n:ℕ) (hn:n∈R) : a≤f n ∧ f n≤b :=
    hA _ (himg ▸ Finset.mem_image.mpr ⟨n,hn,rfl⟩)
  rw [←himg,Finset.sum_image hinj,←Finset.sum_sub_distrib]
  change |∑ n∈R,w n|≤_
  have hsplit := Finset.sum_sdiff (f:=fun n=>|w n|) hC
  have hc : ∑ n∈C,|w n|≤(C.card:ℚ)/((a:ℚ)*(a+1)) := by
    calc _ ≤ ∑ _n∈C,1/((a:ℚ)*(a+1)) := Finset.sum_le_sum (fun n hn=>
          adjacent_reciprocal_change a n (f n) ha (hR n (hC hn)).1 (hfa n (hC hn)).1 (hadj n hn))
         _ = _ := by simp [div_eq_mul_inv]
  have hd : ∑ n∈R\C,|w n|≤((R\C).card:ℚ)*(1/(a:ℚ)-1/(b:ℚ)) := by
    calc _ ≤ ∑ _n∈R\C,(1/(a:ℚ)-1/(b:ℚ)) := Finset.sum_le_sum (fun n hn=>
          interval_reciprocal_change a b n (f n) ha (hR n (Finset.mem_sdiff.mp hn).1)
            (hfa n (Finset.mem_sdiff.mp hn).1))
         _ = _ := by simp <;> ring
  have hh := Finset.abs_sum_le_sum_abs w R
  linarith

/-- If the deficient matching budget is below one common-grid quantum,
    the entire move still has exactly zero reciprocal mass change. -/
theorem deficient_grid_neutral (R A C:Finset ℕ) (f:ℕ→ℕ)
    (a b L:ℕ) (ha:0<a) (hL:0<L)
    (hR:∀ n∈R,a≤n ∧ n≤b) (hA:∀ n∈A,a≤n ∧ n≤b)
    (himg:R.image f=A) (hinj:Set.InjOn f (↑R:Set ℕ))
    (hC:C⊆R) (hadj:∀ n∈C,adjacentSites n (f n))
    (hgrid:∃ k:ℤ,(L:ℚ)*((∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n))=k)
    (hsmall:(L:ℚ)*((C.card:ℚ)/((a:ℚ)*(a+1))+
        ((R\C).card:ℚ)*(1/(a:ℚ)-1/(b:ℚ)))<1) :
    (∑ n∈A,(1:ℚ)/n)=(∑ n∈R,(1:ℚ)/n) := by
  let x := (∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)
  obtain ⟨k,hk⟩ := hgrid
  change (L:ℚ)*x=k at hk
  have hbound := deficient_matching_bound R A C f a b ha hR hA himg hinj hC hadj
  change |x|≤_ at hbound
  have hLq : (0:ℚ)<L := by exact_mod_cast hL
  have hmul := (mul_le_mul_of_nonneg_left hbound hLq.le).trans_lt hsmall
  have hkm : |(k:ℚ)|=(L:ℚ)*|x| := by rw [←hk,abs_mul,abs_of_pos hLq]
  rw [←hkm] at hmul
  have hlo : (-1:ℤ)<k := by exact_mod_cast (abs_lt.mp hmul).1
  have hhi : k<1 := by exact_mod_cast (abs_lt.mp hmul).2
  have hk0:k=0 := by omega
  rw [hk0,Int.cast_zero] at hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hLq.ne')

#print axioms interval_reciprocal_change
#print axioms deficient_matching_bound
#print axioms deficient_grid_neutral
end Erdos287
