import AffineMenuMerge
import CarrierPairCertificate
import EndpointHalfMass
import ForcedRowTargetTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def count38Masks : Finset (Finset ℕ):=
    (Finset.Icc 3 8).powerset.filter (fun S=>3∈S∧8∈S∧6∈S∧
      ∀ n∈Finset.Ico 3 8,n∈S∨n+1∈S)
def count38Menu (k:ℕ):Finset ℤ:=
    (count38Masks.filter (fun S=>S.card=k)).image (fun S=>((∑ n∈S,840/n:ℕ):ℤ))
theorem count38_menu4:count38Menu 4={693,735}:=by decide +kernel
theorem count38_menu5:count38Menu 5={813,855,903}:=by decide +kernel
theorem count38_menu6:count38Menu 6={1023}:=by decide +kernel
theorem count38_all_counts:∀ S∈count38Masks, S.card=4∨S.card=5∨S.card=6:=by decide +kernel
theorem count38_middle_stride:integerDifferenceStep (count38Menu 5) 813=6:=by decide +kernel

theorem count38_affine_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 3 8)
    (hg:gapSafe S 3 8) (h6:6∈S) (hs:∑ n∈S,840/n=840):False:=by
  have hm:S∈count38Masks:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,hg.1,hg.2.1,h6,
    fun n hn=>hg.2.2 n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2⟩
  have hmem:(840:ℤ)∈count38Menu S.card:=by
    apply Finset.mem_image.mpr
    refine ⟨S,Finset.mem_filter.mpr ⟨hm,rfl⟩,?_⟩
    exact_mod_cast hs
  rcases count38_all_counts S hm with h|h|h
  · rw [h,count38_menu4] at hmem; norm_num at hmem
  · rw [h] at hmem
    have hd:=int_step_difference_dvd _ 813 840 hmem
    rw [count38_middle_stride] at hd
    norm_num at hd
  · rw [h,count38_menu6] at hmem;norm_num at hmem
/-- Transfer from the original gap-safe reciprocal sum, using the
actual prime row; the selected endpoint forces 6. -/
theorem count38_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 3 8)
    (hg:gapSafe S 3 8) (hm:gridMass S=1):False:=by
  have hA:∀ n∈S,0<n∧n≤8:=by intro n hn;have :=Finset.mem_Icc.mp (hS hn);omega
  letI:Fact (Nat.Prime 3):=⟨by decide⟩
  have hpool:ordinaryRowCofactors S 3⊆({1,2}:Finset ℕ):=by
    intro j hj
    have h:=hA _ ((ordinary_row_image_mem S 3 j (by decide)).mp hj)
    simp
    omega
  have hpass:=sum_one_modular_pass S 8 3 hA (by decide +kernel) hm
  have hnum:=actual_forced_row_numerator S {1,2} 8 3 2 (by decide) (by decide) hA hpool (by decide +kernel) hpass
  have hmem:1∈ordinaryRowCofactors S 3:=(ordinary_row_image_mem S 3 1 (by decide)).mpr hg.1
  have htest:∀ J∈({1,2}:Finset ℕ).powerset,1∈J→3∣∑ j∈J,2/j→2∈J:=by decide +kernel
  have h6:6∈S:=(ordinary_row_image_mem S 3 2 (by decide)).mp
     (htest _ (Finset.mem_powerset.mpr hpool) hmem hnum)
  have hclear:(∑ n∈S,840/n)=840:=by
    have he:(∑ n∈S,((840/n:ℕ):ℚ))=(840:ℚ)*gridMass S:=by
      unfold gridMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hdiv: n∣840:=by
        obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (hS hn)
        interval_cases n <;> decide
      have hmul:((840/n:ℕ):ℚ)*n=840:=by exact_mod_cast Nat.div_mul_cancel hdiv
      have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
      field_simp
      linarith
    rw [hm,mul_one,←Nat.cast_sum] at he
    exact_mod_cast he
  exact count38_affine_exclusion S hS hg h6 hclear
#print axioms count38_actual_exclusion
#print axioms count38_middle_stride
#print axioms count38_affine_exclusion
end Erdos287
