import Mathlib.Tactic
import MomentNewtonReconstruction
open scoped BigOperators
open Finset
namespace ReciprocalMomentReconstruction
noncomputable section

def E {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι→ℤ) (j : ℕ) :=
    MomentNewtonReconstruction.e x j

theorem last_E {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι→ℤ) :
    E x (Fintype.card ι) = ∏ i,x i := by
  simp only [E,MomentNewtonReconstruction.e,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.esymm_map_val,←Finset.card_univ,Finset.powersetCard_self,Finset.sum_singleton]

theorem penultimate_E {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι→ℤ) (hr : 0<Fintype.card ι) :
    E x (Fintype.card ι-1) = ∑ i : ι, ∏ j ∈ (Finset.univ : Finset ι).erase i,x j := by
  classical
  simp only [E,MomentNewtonReconstruction.e,MvPolynomial.aeval_esymm_eq_multiset_esymm,Finset.esymm_map_val]
  symm
  apply Finset.sum_bij (fun i hi => (Finset.univ : Finset ι).erase i)
  · intro i hi
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.erase_subset _ _,by simp [Finset.card_erase_of_mem]⟩
  · intro i hi j hj he
    by_contra hne
    have hjm : j ∈ (Finset.univ : Finset ι).erase i := by simp [Ne.symm hne]
    rw [he] at hjm
    simpa using hjm
  · intro t ht
    have htc := (Finset.mem_powersetCard.mp ht).2
    have hcard : ((Finset.univ : Finset ι)\t).card=1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t),Finset.card_univ,htc]
      omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i,Finset.mem_univ _,?_⟩
    ext j
    have hj := Finset.ext_iff.mp hi j
    simp at hj ⊢
    tauto
  · intro i hi
    rfl

theorem reciprocal_times_product {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι→ℤ)
    (hr : 0<Fintype.card ι) (hx : ∀ i,x i≠0) :
    (∑ i : ι, (1:ℚ)/(x i:ℚ))*(E x (Fintype.card ι):ℚ) =
      (E x (Fintype.card ι-1):ℚ) := by
  classical
  rw [last_E,penultimate_E x hr]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.mul_prod_erase Finset.univ (fun j => (x j:ℚ)) hi]
  have hn : (x i:ℚ)≠0 := by exact_mod_cast hx i
  field_simp

theorem reciprocal_moment_poly_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι→ℤ)
    (hr : 0<Fintype.card ι) (hx : ∀ i,0<x i) (hy : ∀ i,0<y i)
    (hm : ∀ j<Fintype.card ι,MomentNewtonReconstruction.p x j=MomentNewtonReconstruction.p y j)
    (hrec : (∑ i : ι,(1:ℚ)/(x i:ℚ)) = ∑ i : ι,(1:ℚ)/(y i:ℚ)) :
    ((Finset.univ.val.map x).map fun t=>Polynomial.X-Polynomial.C t).prod =
    ((Finset.univ.val.map y).map fun t=>Polynomial.X-Polynomial.C t).prod := by
  have he : ∀ j<Fintype.card ι, E x j=E y j := by
    intro j hj
    exact MomentNewtonReconstruction.esymm_eq_of_moments x y (Fintype.card ι-1)
      (fun k hk=>hm k (by omega)) j (by omega)
  have h1 := reciprocal_times_product x hr (fun i=>ne_of_gt (hx i))
  have h2 := reciprocal_times_product y hr (fun i=>ne_of_gt (hy i))
  have hpen : Fintype.card ι-1 < Fintype.card ι := by omega
  rw [hrec,he (Fintype.card ι-1) hpen] at h1
  rw [←h2] at h1
  have hpos : 0 < ∑ i : ι,(1:ℚ)/(y i:ℚ) := by
    apply Finset.sum_pos
    · intro i hi
      have hh := hy i
      positivity
    · exact Finset.card_pos.mp (by simpa using hr)
  have hlast : E x (Fintype.card ι)=E y (Fintype.card ι) := by
    exact_mod_cast mul_left_cancel₀ (ne_of_gt hpos) h1
  have heall : ∀ j≤Fintype.card ι,E x j=E y j := fun j hj => by
    rcases lt_or_eq_of_le hj with h|rfl
    · exact he j h
    · exact hlast
  rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map,Finset.card_val,Finset.card_univ]
  apply Finset.sum_congr rfl
  intro j hj
  have h := heall j (by have := Finset.mem_range.mp hj; omega)
  simp only [E,MomentNewtonReconstruction.e,MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]

theorem reciprocal_moment_image_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι→ℤ)
    (hr : 0<Fintype.card ι) (hx : ∀ i,0<x i) (hy : ∀ i,0<y i)
    (hm : ∀ j<Fintype.card ι,MomentNewtonReconstruction.p x j=MomentNewtonReconstruction.p y j)
    (hrec : (∑ i : ι,(1:ℚ)/(x i:ℚ)) = ∑ i : ι,(1:ℚ)/(y i:ℚ)) :
    Set.range x=Set.range y := by
  have he:=reciprocal_moment_poly_eq x y hr hx hy hm hrec
  ext a
  have hah := congrArg (Polynomial.eval a) he
  simp only [Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_apply,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hah
  constructor
  · rintro ⟨i,rfl⟩
    have hz : ((Finset.univ.val.map fun j=>x i-x j).prod)=0 := by
      apply Multiset.prod_eq_zero_iff.mpr
      exact Multiset.mem_map.mpr ⟨i,by simp,by simp⟩
    rw [hz] at hah
    obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hah.symm)
    exact ⟨b,by omega⟩
  · rintro ⟨i,rfl⟩
    have hz : ((Finset.univ.val.map fun j=>y i-y j).prod)=0 := by
      apply Multiset.prod_eq_zero_iff.mpr
      exact Multiset.mem_map.mpr ⟨i,by simp,by simp⟩
    rw [hz] at hah
    obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hah)
    exact ⟨b,by omega⟩

def sampleA : Fin 4→ℤ := ![1,5,8,12]
def sampleB : Fin 4→ℤ := ![2,3,10,11]
theorem lower_moments_pass :
    (∀ j : Fin 4,MomentNewtonReconstruction.p sampleA j.val=MomentNewtonReconstruction.p sampleB j.val) ∧
    (∑ i : Fin 4,(1:ℚ)/(sampleB i:ℚ)) < 676/625 ∧
    (676/625:ℚ) < ∑ i : Fin 4,(1:ℚ)/(sampleA i:ℚ) := by
  decide +kernel

theorem target_product625 (x : Fin 4→ℤ) (hx : ∀ i,0<x i)
    (hm : ∀ j<4,MomentNewtonReconstruction.p x j=MomentNewtonReconstruction.p sampleA j)
    (hrec : (∑ i : Fin 4,(1:ℚ)/(x i:ℚ))=676/625) :
    ∏ i,x i=625 := by
  have he := MomentNewtonReconstruction.esymm_eq_of_moments x sampleA 3
      (fun j hj=>hm j (by omega)) 3 (by omega)
  have hE : E sampleA 3=676 := by
    rw [show 3=Fintype.card (Fin 4)-1 by decide, penultimate_E sampleA (by decide)]
    decide +kernel
  have ht := reciprocal_times_product x (by decide) (fun i=>ne_of_gt (hx i))
  change E x 3=E sampleA 3 at he
  rw [hrec,last_E] at ht
  change (676/625:ℚ)*(↑(∏ i,x i):ℚ)=↑(E x 3) at ht
  rw [he,hE] at ht
  have hh : (↑(∏ i,x i):ℚ)=625 := by linarith
  exact_mod_cast hh

theorem four_distinct_target_excluded (x : Fin 4→ℤ) (hx : ∀ i,0<x i)
    (hinj : Function.Injective x)
    (hm : ∀ j<4,MomentNewtonReconstruction.p x j=MomentNewtonReconstruction.p sampleA j)
    (hrec : (∑ i : Fin 4,(1:ℚ)/(x i:ℚ))=676/625) : False := by
  have hprod := target_product625 x hx hm hrec
  have hsum : (∑ i : Fin 4,x i)=26 := by
    have h:=hm 1 (by decide)
    simp only [MomentNewtonReconstruction.p,pow_one] at h
    have hh : (∑ i : Fin 4,sampleA i)=26 := by decide +kernel
    exact h.trans hh
  have hbound : ∀ i,x i≤26 := by
    intro i
    rw [←hsum]
    exact Finset.single_le_sum (fun j hj => (hx j).le) (Finset.mem_univ i)
  have hdiv : ∀ i,x i∣625 := by
    intro i
    rw [←hprod]
    exact Finset.dvd_prod_of_mem x (Finset.mem_univ i)
  have hvals : ∀ i,x i=1 ∨ x i=5 ∨ x i=25 := by
    intro i
    have h1:=hx i
    have h2:=hbound i
    have h3:=hdiv i
    interval_cases hxi : x i <;> (norm_num at h3; try norm_num)
  have hcard : (Finset.univ.image x).card=4 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  have hsub : Finset.univ.image x ⊆ ({1,5,25}:Finset ℤ) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hh:=hvals i
    simpa using hh
  have hl:=Finset.card_le_card hsub
  rw [hcard] at hl
  norm_num at hl

#print axioms four_distinct_target_excluded
#print axioms target_product625
#print axioms reciprocal_moment_image_eq
#print axioms reciprocal_moment_poly_eq
#print axioms reciprocal_times_product

end
end ReciprocalMomentReconstruction
