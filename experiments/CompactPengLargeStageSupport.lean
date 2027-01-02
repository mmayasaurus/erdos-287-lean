import CompactPengRosserRosserWeightsChen
import CompactPengRosserScaleBudget
namespace Erdos287.CompactPole
noncomputable section
open Finset Chen.LinearSieve Real
set_option maxHeartbeats 1000000

theorem compact_large_stage_coeff_support (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N) (q:ℕ)
    (hc:rosserCoefficient (compactLargeStage N) ⌈N^(1/4:ℝ)⌉₊ true (compactRosserLevel N) q≠0):
    q∣∏ p∈compactLargeStage N,p ∧ (q:ℝ)<compactRosserLevel N :=by
  have hN:1<N:=(by norm_num:(1:ℝ)<2).trans_le
    (by linarith only [compact_peng_inner_ge k N (by omega) hscale])
  have hD:1<compactRosserLevel N:=by unfold compactRosserLevel;exact one_lt_rpow hN (by norm_num)
  let P:=compactLargeStage N
  let Z:=⌈N^(1/4:ℝ)⌉₊
  have hp:∀ p∈P,p.Prime:=fun p hp=>(compact_stage_members k N hk hscale).2 p hp |>.1
  have H:∃ ps∈rosserTerms P Z true (compactRosserLevel N),ps.prod=q:=by
    by_contra H
    apply hc
    exact dif_neg H
  obtain ⟨ps,hps,rfl⟩:=H
  refine ⟨?_,?_⟩
  · apply (descending_primes_prod_dvd
      (fun p h=>hp p (mem_rosserTerms_factors P Z true _ hps p h).1)
      (mem_rosserTerms_pairwise P Z true _ hps) _).mpr
    intro p hm
    exact dvd_prod_of_mem (fun p:ℕ=>p) (mem_rosserTerms_factors P Z true _ hps p hm).1
  · exact mem_rosserTerms_prod_lt P (fun p hpP=>(hp p hpP).two_le) Z true _ hD hps
#print axioms compact_large_stage_coeff_support
end
end Erdos287.CompactPole
