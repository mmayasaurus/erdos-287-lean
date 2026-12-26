import FrozenVariableRepair
open scoped BigOperators
namespace GreedyPrefixPack
/-- A sparse compatible frozen assignment preserves a wide
variable-cardinality mass envelope. The baseline hole set may be any
independent interior mask, including the alternating one. -/
theorem frozen_variable_mass_transfer (F R H : Finset ℕ) (a b D m : ℕ) (T : ℚ)
    (ha : 0<a) (hab : a≤b)
    (hF : ∀ n∈F,a<n ∧ n<b) (hH : ∀ n∈H,a<n ∧ n<b)
    (hFR : Disjoint F R) (hFi : ∀ n∈F,n+1∉F) (hHi : ∀ n∈H,n+1∉H)
    (hsupp : ∀ n∈Finset.Icc a b,¬m∣D/n → n∈F∪R)
    (hlo : (∑ n∈Finset.Icc a b\H,(1:ℚ)/n)+((R.card+2*F.card:ℕ):ℚ)/a≤T)
    (hhi : T+(F.card:ℚ)/a≤∑ n∈Finset.Icc a b,(1:ℚ)/n) :
    ∃ C : Finset ℕ,C⊆Finset.Icc a b ∧ gapSafe C a b ∧ Disjoint F C ∧
      (∀ n∈R,n∈Finset.Icc a b→n∈C) ∧
      (∑ n∈C,(D/n:ℕ))%m=(∑ n∈Finset.Icc a b\F,(D/n:ℕ))%m ∧
      0≤T-(∑ n∈C,(1:ℚ)/n) ∧ T-(∑ n∈C,(1:ℚ)/n)≤1/(a:ℚ) := by
  classical
  let U := Finset.Ioo a b
  have hFU : F⊆U := fun n hn=>Finset.mem_Ioo.mpr (hF n hn)
  have hHU : H⊆U := fun n hn=>Finset.mem_Ioo.mpr (hH n hn)
  obtain ⟨G,hGU,hFG,hRG,hGi,hGc,hLost⟩ := variable_repair U F R H hFU hHU hFR hFi hHi
  let I := Finset.Icc a b
  let A := I\G
  let B := I\F
  have hGI : G⊆I := fun n hn=>Finset.mem_Icc.mpr ⟨(Finset.mem_Ioo.mp (hGU hn)).1.le,(Finset.mem_Ioo.mp (hGU hn)).2.le⟩
  have hFI : F⊆I := hFG.trans hGI
  have hHI : H⊆I := fun n hn=>Finset.mem_Icc.mpr ⟨(hH n hn).1.le,(hH n hn).2.le⟩
  have hAB : A⊆B := fun n hn=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hn).1,fun hf=>(Finset.mem_sdiff.mp hn).2 (hFG hf)⟩
  have hBI : B⊆I := Finset.sdiff_subset
  have hAg : gapSafe A a b := independent_hole_keep G a b hab (fun n hn=>Finset.mem_Ioo.mp (hGU hn)) hGi
  have hsupport : A∩(I.filter fun n=>¬m∣D/n)=B∩(I.filter fun n=>¬m∣D/n) := by
    apply Finset.Subset.antisymm
    · exact Finset.inter_subset_inter_right hAB
    · intro n hn
      obtain ⟨hnB,hnD⟩ := Finset.mem_inter.mp hn
      obtain ⟨hnI,hnm⟩ := Finset.mem_filter.mp hnD
      have hnR : n∈R := (Finset.mem_union.mp (hsupp n hnI hnm)).resolve_left (Finset.mem_sdiff.mp hnB).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnI,fun hg=>(Finset.disjoint_left.mp hRG) hnR hg⟩,hnD⟩
  have hw (n : ℕ) (hn : n∈I) : (1:ℚ)/n≤1/(a:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
  have hFmass : ∑ n∈F,(1:ℚ)/n≤(F.card:ℚ)/a := by
    calc
      _ ≤ ∑ n∈F,1/(a:ℚ) := Finset.sum_le_sum (fun n hn=>hw n (hFI hn))
      _ = _ := by simp [div_eq_mul_inv]
  have hLmass : ∑ n∈H\G,(1:ℚ)/n≤((R.card+2*F.card:ℕ):ℚ)/a := by
    calc
      _ ≤ ∑ n∈H\G,1/(a:ℚ) := Finset.sum_le_sum (fun n hn=>hw n (hHI (Finset.mem_sdiff.mp hn).1))
      _ = ((H\G).card:ℚ)/a := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hLost) (by positivity)
  have hsplit := Finset.sum_sdiff (f:=fun n : ℕ=>(1:ℚ)/n) hFI
  have hBm : T≤∑ n∈B,(1:ℚ)/n := by
    change T≤∑ n∈I\F,(1:ℚ)/n
    change T+(F.card:ℚ)/a≤∑ n∈I,(1:ℚ)/n at hhi
    linarith
  have hA' : A⊆(I\H)∪(H\G) := by
    intro n hn
    obtain ⟨hnI,hnG⟩ := Finset.mem_sdiff.mp hn
    by_cases h:n∈H
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hnG⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI,h⟩)
  have hAm : ∑ n∈A,(1:ℚ)/n≤T := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hA' (fun i hi hn=>by positivity : ∀ i∈(I\H)∪(H\G),i∉A→0≤(1:ℚ)/i)
    have hdis : Disjoint (I\H) (H\G) := Finset.disjoint_left.mpr (fun n h1 h2=>(Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
    rw [Finset.sum_union hdis] at hh
    change (∑ n∈I\H,(1:ℚ)/n)+((R.card+2*F.card:ℕ):ℚ)/a≤T at hlo
    linarith
  obtain ⟨C,hAC,hCB,hCg,hres,hcl,hch⟩ := frozen_variable_card_bracket I A B a b D m T ha (by rfl) hAB hBI hAg hsupport hAm hBm
  have hresAB := frozen_product_preserves I A B D m (hAB.trans hBI) hBI hsupport
  refine ⟨C,hCB.trans hBI,hCg,?_,?_,hres.trans hresAB,hcl,hch⟩
  · exact Finset.disjoint_left.mpr (fun n hn hc=>(Finset.mem_sdiff.mp (hCB hc)).2 hn)
  · intro n hn hnI
    exact hAC (Finset.mem_sdiff.mpr ⟨hnI,fun hg=>(Finset.disjoint_left.mp hRG) hn hg⟩)
#print axioms frozen_variable_mass_transfer
end GreedyPrefixPack

namespace GreedyPrefixPack
/-- The variable-cardinality barrier for one actual joint modulus
whose support has a compatible assignment. The support-budget bound
can be substituted into the required additive mass margins. -/
theorem frozen_product_target_near (a b D m : ℕ) (F H : Finset ℕ) (T : ℚ)
    (ha : 0<a) (hab : a≤b)
    (hF : ∀ n∈F,a<n ∧ n<b ∧ ¬m∣D/n)
    (hH : ∀ n∈H,a<n ∧ n<b) (hFi : ∀ n∈F,n+1∉F) (hHi : ∀ n∈H,n+1∉H)
    (hlo : (∑ n∈Finset.Icc a b\H,(1:ℚ)/n)+
      ((((Finset.Icc a b).filter (fun n=>¬m∣D/n)).card+F.card:ℕ):ℚ)/ (a:ℚ)≤T)
    (hhi : T+(F.card:ℚ)/a≤∑ n∈Finset.Icc a b,(1:ℚ)/n)
    (hres : (∑ n∈Finset.Icc a b\F,(D/n:ℕ))%m=D%m) :
    ∃ C : Finset ℕ,C⊆Finset.Icc a b ∧ gapSafe C a b ∧
      (∑ n∈C,(D/n:ℕ))%m=D%m ∧
      0≤T-(∑ n∈C,(1:ℚ)/n) ∧ T-(∑ n∈C,(1:ℚ)/n)≤1/(a:ℚ) := by
  classical
  let J := (Finset.Icc a b).filter (fun n=>¬m∣D/n)
  let R := J\F
  have hFJ : F⊆J := by
    intro n hn
    obtain ⟨h1,h2,h3⟩ := hF n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1.le,h2.le⟩,h3⟩
  have hFR : Disjoint F R := Finset.disjoint_left.mpr (fun n hn hr=>(Finset.mem_sdiff.mp hr).2 hn)
  have hcard : R.card+2*F.card=J.card+F.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hFJ]
    have hle := Finset.card_le_card hFJ
    omega
  have hsupp : ∀ n∈Finset.Icc a b,¬m∣D/n → n∈F∪R := by
    intro n hn hd
    by_cases hf:n∈F
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hn,hd⟩,hf⟩)
  obtain ⟨C,hC,hCg,_,_,hc,hl,hh⟩ := frozen_variable_mass_transfer F R H a b D m T ha hab
    (fun n hn=>⟨(hF n hn).1,(hF n hn).2.1⟩) hH hFR hFi hHi hsupp
    (by rw [hcard]; exact hlo) hhi
  exact ⟨C,hC,hCg,hc.trans hres,hl,hh⟩
#print axioms frozen_product_target_near
end GreedyPrefixPack
