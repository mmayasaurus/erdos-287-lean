import RebuiltGridData
import LargePoleGridHighFast
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rb_Hincludes : lpH⊆rbH := by decide +kernel
theorem rb_sub : rbA⊆Finset.Icc 350 1600 := Finset.sdiff_subset
theorem rb_smooth : ∀ d∈rbA,boundedPrimePowers d 800 := by
  intro d hd p hp
  have hb:=Finset.mem_Icc.mp (rb_sub hd)
  have h0:0<d:=by omega
  have hD:d∣Nat.lcmUpto 800 := by
    by_cases h:d≤800
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h0,h⟩)
    · have hnot : d∉lpExcludedList := by
        intro hm
        have ht:d∈lpExcludedList.toFinset:=List.mem_toFinset.mpr hm
        rw [lp_excluded_eq] at ht
        exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (rb_Hincludes ht))
      have hh:=lp_good_of_range d (by omega) hb.2
      simp [lpGood,hnot,lpGoodFactor] at hh
      obtain ⟨hu,hv,huB,hvB,hcop,he⟩:=hh
      have hdv:0<d/lpFactor d:=Nat.div_pos hv.2 hv.1
      rw [←he]
      exact hcop.mul_dvd_of_dvd_of_dvd (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hu,huB⟩)) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hdv,hvB⟩))
  have hle:=((Nat.factorization_le_iff_dvd h0.ne' (Nat.lcmUpto_ne_zero 800)).2 hD) p
  rw [Nat.factorization_lcmUpto 800 hp] at hle
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by decide))
theorem rb_high : Nat.lcmUpto 1600/Nat.lcmUpto 800∣∑ d∈rbA,Nat.lcmUpto 1600/d := by
  apply Finset.dvd_sum
  intro d hd
  have h:=Finset.mem_Icc.mp (rb_sub hd)
  exact threshold_lcm_preserved 1600 800 d (by decide) ⟨by omega,h.2⟩ (rb_smooth d hd)
#print axioms rb_high
end Erdos287
