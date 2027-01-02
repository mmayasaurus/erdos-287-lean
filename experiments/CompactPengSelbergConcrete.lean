import CompactPengSelbergPrimeSieve
import CompactPengSelbergScales
import CompactPengSelbergSquareExpansion
namespace Erdos287.CompactPole
noncomputable section
open Finset Real Erdos287.Selberg
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000

def compactSmallSieve (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):BoundingSieve :=
  primeSieve (compactSmallStage N)
    (fun p hp=>(compact_stage_members k N hk hscale).1 p hp |>.1)
    (fun p hp=>by have H:=(compact_stage_members k N hk hscale).1 p hp |>.2.1;omega)
    ∅ (fun _=>0) (fun _=>le_rfl) 0

theorem compact_small_stage_main (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    let S:=compactSmallSieve k N hk hscale
    (∑ d∈S.prodPrimes.divisors,expandedCoefficient S (compactSelbergLevel N) d * primeDensity d)≤
      (∏ p∈compactSmallStage N,(1-1/((p:ℝ)-1)))/(1-1/(10:ℝ)^9):=by
  let S:=compactSmallSieve k N hk hscale
  let u:=⌊compactMiddleScale N⌋₊
  have hfac:S.prodPrimes.primeFactors=compactSmallStage N:=Nat.primeFactors_prod
    (fun p hp=>(compact_stage_members k N hk hscale).1 p hp |>.1)
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv:(10:ℝ)^24≤log N:=(by norm_num:(10:ℝ)^24≤2^1000).trans hvbig
  have hmid:log (compactMiddleScale N)=log N/(10:ℝ)^18:=by unfold compactMiddleScale;rw [log_rpow hN];ring
  have hlog:8≤log (compactMiddleScale N):=by rw [hmid];norm_num at hv ⊢;linarith only [hv]
  have hmid0:0<compactMiddleScale N:=by unfold compactMiddleScale;positivity
  have hu2:2≤u:=Nat.le_floor (by norm_num;linarith only [log_le_self hmid0.le,hlog])
  have hu0:0<(u:ℝ):=by exact_mod_cast (show 0<u by omega)
  have hfloor:compactMiddleScale N≤2*(u:ℝ):=by
    have H:=Nat.lt_floor_add_one (compactMiddleScale N)
    change compactMiddleScale N<(u:ℝ)+1 at H
    have H2:(2:ℝ)≤u:=by exact_mod_cast hu2
    linarith
  have hulog:6≤log (u:ℝ):=by
    have H:=log_le_log hmid0 hfloor
    rw [log_mul (by norm_num) hu0.ne'] at H
    linarith only [H,hlog,log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hlogu:log (u:ℝ)≤log (compactMiddleScale N):=log_le_log hu0 (Nat.floor_le hmid0.le)
  obtain ⟨hR,hBudget,hSupport⟩:=compact_selberg_level_scales k N hk hscale
  have hPu:∀ p∈S.prodPrimes.primeFactors,p≤u:=by
    rw [hfac]
    intro p hp
    exact Nat.le_floor ((compact_stage_members k N hk hscale).1 p hp |>.2.2.le)
  have hν:∀ p∈S.prodPrimes.primeFactors,S.nu p=1/((p:ℝ)-1):=by
    intro p hp
    exact primeDensity_prime (Nat.prime_of_mem_primeFactors hp)
  have H:=primeDensity_main_le S hulog hR hPu hν (show (1/(10:ℝ)^9)<1 by norm_num)
    ((mul_le_mul_of_nonneg_left hlogu (by norm_num:0≤(4:ℝ))).trans hBudget)
  have hsurv:survivalProduct S=∏ p∈compactSmallStage N,(1-1/((p:ℝ)-1)):=by
    unfold survivalProduct
    rw [hfac]
    apply prod_congr rfl
    intro p hp
    rw [hν p (hfac.symm ▸ hp)]
  rw [hsurv] at H
  exact H
#print axioms compact_small_stage_main
#print axioms abs_truncatedSelbergOptimalLambda_le_one
end
end Erdos287.CompactPole
