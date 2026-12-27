import AffineMenuMerge
import CarrierPairCertificate
import ActualSparseRows
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Enumerating only the free sites between the forced anchors gives
-- 4,096 possibilities rather than all 2^20 subsets.
def c524Base:Finset ℕ:={5,12,14,22,24}
def c524Free:Finset ℕ:={6,7,8,9,10,11,15,16,17,18,19,20,21}
def c524Left:Finset (Finset ℕ):=
    (Finset.Icc 6 11).powerset.filter (fun S=>∀ n∈Finset.Ico 6 11,n∈S∨n+1∈S)
def c524Right:Finset (Finset ℕ):=
    (Finset.Icc 15 21).powerset.filter (fun S=>∀ n∈Finset.Ico 15 21,n∈S∨n+1∈S)
def c524Masks:Finset (Finset ℕ):=
    (c524Left×ˢc524Right).image (fun P=>P.1∪P.2∪c524Base)
def c524D:ℕ:=5354228880
def c524Num (S:Finset ℕ):ℤ:=((∑ n∈S,c524D/n:ℕ):ℤ)
def c524LMenu:Finset ℤ:=c524Left.image c524Num
def c524RMenu:Finset ℤ:=c524Right.image c524Num
def c524LCount (k:ℕ):Finset ℤ:=(c524Left.filter (fun S=>S.card=k)).image c524Num
def c524RCount (k:ℕ):Finset ℤ:=(c524Right.filter (fun S=>S.card=k)).image c524Num

theorem c524_left_aggregate :
    1846552240∈c524LMenu ∧ 3943625218∈c524LMenu ∧
    (∀ x∈c524LMenu,1846552240≤x∧x≤3943625218) ∧
    integerDifferenceStep c524LMenu 1846552240=193154:=by decide +kernel
theorem c524_right_aggregate :
    899807909∈c524RMenu ∧ 2108475941∈c524RMenu ∧
    (∀ x∈c524RMenu,899807909≤x∧x≤2108475941) ∧
    integerDifferenceStep c524RMenu 899807909=3289:=by decide +kernel

theorem c524_aggregate_pass :
    (5112303495:ℤ)≤c524D ∧ (c524D:ℤ)≤8418044505 ∧
    (Nat.gcd (integerDifferenceStep c524LMenu 1846552240)
      (integerDifferenceStep c524RMenu 899807909):ℤ)∣(c524D:ℤ)-5112303495:=by
  rw [c524_left_aggregate.2.2.2,c524_right_aggregate.2.2.2]
  decide +kernel

theorem c524_left_count3 : c524LCount 3 = {1846552240,1895227048,1969591338,2097072978}:=by decide +kernel
theorem c524_right_count3:c524RCount 3={899807909}:=by decide +kernel
theorem c524_count11_step:integerDifferenceStep (c524LCount 3) 2097072978=193154:=by
  rw [c524_left_count3];decide +kernel
theorem c524_left_card : ∀ L∈c524Left,3≤L.card ∧
    (L.card>3→(2381975128:ℤ)≤c524Num L):=by decide +kernel
theorem c524_right_card : ∀ R∈c524Right,3≤R.card ∧
    (R.card>3→(1154771189:ℤ)≤c524Num R):=by decide +kernel
theorem c524_num_base:c524Num c524Base=2365943346:=by decide +kernel
theorem c524_left_sub (L:Finset ℕ) (h:L∈c524Left): L⊆Finset.Icc 6 11:=
  Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
theorem c524_right_sub (R:Finset ℕ) (h:R∈c524Right): R⊆Finset.Icc 15 21:=
  Finset.mem_powerset.mp (Finset.mem_filter.mp h).1

theorem c524_strict_affine_exclusion (S:Finset ℕ) (hS:S∈c524Masks)
    (hs:c524Num S=c524D):False:=by
  obtain ⟨⟨L,R⟩,hmem,rfl⟩:=Finset.mem_image.mp hS
  obtain ⟨hL,hR⟩:=Finset.mem_product.mp hmem
  have hLs:=c524_left_sub L hL
  have hRs:=c524_right_sub R hR
  have hd:Disjoint L R:=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1:=Finset.mem_Icc.mp (hLs hn)
    have h2:=Finset.mem_Icc.mp (hRs hm)
    omega
  have hdB:Disjoint (L∪R) c524Base:=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp [c524Base] at hm
    rcases Finset.mem_union.mp hn with h|h
    · have h1:=Finset.mem_Icc.mp (hLs h);omega
    · have h1:=Finset.mem_Icc.mp (hRs h);omega
  have he : c524Num (L∪R∪c524Base)=c524Num L+c524Num R+c524Num c524Base:=by
    unfold c524Num
    rw [Finset.sum_union hdB,Finset.sum_union hd]
    push_cast
    rfl
  change c524Num (L∪R∪c524Base)=c524D at hs
  rw [he,c524_num_base] at hs
  have hlm:c524Num L∈c524LMenu:=Finset.mem_image.mpr ⟨L,hL,rfl⟩
  have hrm:c524Num R∈c524RMenu:=Finset.mem_image.mpr ⟨R,hR,rfl⟩
  have hl:=c524_left_aggregate.2.2.1 _ hlm
  have hr:=c524_right_aggregate.2.2.1 _ hrm
  have hLc:=c524_left_card L hL
  have hRc:=c524_right_card R hR
  have hL3:L.card=3:=by
    by_contra hh
    have h:=hLc.2 (by omega)
    norm_num [c524D] at hs
    linarith
  have hR3:R.card=3:=by
    by_contra hh
    have h:=hRc.2 (by omega)
    norm_num [c524D] at hs
    linarith
  have hLm:c524Num L∈c524LCount 3:=Finset.mem_image.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,hL3⟩,rfl⟩
  have hRm:c524Num R∈c524RCount 3:=Finset.mem_image.mpr ⟨R,Finset.mem_filter.mpr ⟨hR,hR3⟩,rfl⟩
  rw [c524_right_count3] at hRm
  simp at hRm
  have hstep:=int_step_difference_dvd _ 2097072978 (c524Num L) hLm
  rw [c524_count11_step] at hstep
  have hnum:c524Num L=2088477625:=by norm_num [c524D] at hs; linarith
  rw [hnum] at hstep
  norm_num at hstep

/-- Complete transfer from actual sum one via forced empty prime
rows 13 and 23, with their mandatory neighbors. -/
theorem c524_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 5 24)
    (hg:gapSafe S 5 24) (hm:gridMass S=1):False:=by
  have hA:∀ n∈S,0<n∧n≤24:=by
    intro n hn;have :=Finset.mem_Icc.mp (hS hn);omega
  have hden:(gridMass S).den∣1:=by rw [hm]; decide
  have h13:13∉S:=by
    intro h
    have hh:=actual_positive_occupancy_lower S 24 13 1 1 1 (by decide) (by decide) hA (by decide) hden (by decide) (by decide)
      ⟨13,h,by decide⟩
    have hsub:maxPowerCofactors S 13 1⊆({1}:Finset ℕ):=by
      intro j hj
      have he:=hA _ ((max_power_cofactor_carrier S 13 1 j (by decide)).mp hj)
      norm_num at he
      simp
      omega
    have :=Finset.card_le_card hsub
    simp at this
    omega
  have h23:23∉S:=by
    intro h
    have hh:=actual_positive_occupancy_lower S 24 23 1 1 1 (by decide) (by decide) hA (by decide) hden (by decide) (by decide)
      ⟨23,h,by decide⟩
    have hsub:maxPowerCofactors S 23 1⊆({1}:Finset ℕ):=by
      intro j hj
      have he:=hA _ ((max_power_cofactor_carrier S 23 1 j (by decide)).mp hj)
      norm_num at he
      simp
      omega
    have :=Finset.card_le_card hsub
    simp at this
    omega
  have h12:12∈S:=(hg.2.2 12 (by decide) (by decide)).resolve_right h13
  have h14:14∈S:=(hg.2.2 13 (by decide) (by decide)).resolve_left h13
  have h22:22∈S:=(hg.2.2 22 (by decide) (by decide)).resolve_right h23
  have h5:=hg.1
  have h24:=hg.2.1
  have hB:c524Base⊆S:=by
    intro n hn;simp [c524Base] at hn;rcases hn with rfl|rfl|rfl|rfl|rfl <;> assumption
  let L:=S∩Finset.Icc 6 11
  let R:=S∩Finset.Icc 15 21
  have hL:L∈c524Left:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
    intro n hn
    have hni:=Finset.mem_Ico.mp hn
    rcases hg.2.2 n (by omega) (by omega) with h|h
    · exact Or.inl (Finset.mem_inter.mpr ⟨h,Finset.mem_Icc.mpr (by omega)⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨h,Finset.mem_Icc.mpr (by omega)⟩)
  have hR:R∈c524Right:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
    intro n hn
    have hni:=Finset.mem_Ico.mp hn
    rcases hg.2.2 n (by omega) (by omega) with h|h
    · exact Or.inl (Finset.mem_inter.mpr ⟨h,Finset.mem_Icc.mpr (by omega)⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨h,Finset.mem_Icc.mpr (by omega)⟩)
  have hpart:L∪R∪c524Base=S:=by
    ext n
    simp only [L,R,Finset.mem_union,Finset.mem_inter,Finset.mem_Icc,c524Base,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ((h|h)|h)
      · exact h.1
      · exact h.1
      · rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro hn
      have hi:=Finset.mem_Icc.mp (hS hn)
      have hn13:n≠13:=fun he=>h13 (he ▸ hn)
      have hn23:n≠23:=fun he=>h23 (he ▸ hn)
      by_cases h:6≤n∧n≤11
      · exact Or.inl (Or.inl ⟨hn,h⟩)
      by_cases h':15≤n∧n≤21
      · exact Or.inl (Or.inr ⟨hn,h'⟩)
      · right; omega
  have hs:S∈c524Masks:=Finset.mem_image.mpr ⟨(L,R),Finset.mem_product.mpr ⟨hL,hR⟩,hpart⟩
  have hclear:(∑ n∈S,c524D/n)=c524D:=by
    have he:(∑ n∈S,((c524D/n:ℕ):ℚ))=(c524D:ℚ)*gridMass S:=by
      unfold gridMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hd:n∣c524D:=by
        obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (hS hn)
        interval_cases n <;> decide +kernel
      have hmul:((c524D/n:ℕ):ℚ)*n=c524D:=by exact_mod_cast Nat.div_mul_cancel hd
      have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
      field_simp
      linarith
    rw [hm,mul_one,←Nat.cast_sum] at he
    exact_mod_cast he
  exact c524_strict_affine_exclusion S hs (by unfold c524Num; exact_mod_cast hclear)
#print axioms c524_aggregate_pass
#print axioms c524_count11_step
#print axioms c524_actual_exclusion
end Erdos287
