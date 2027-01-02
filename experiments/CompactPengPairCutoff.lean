import CompactPengPairSurvival
import CompactPengSmallPrimeCutoff
import CompactPengActualPresieve
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000
def compactLastSiftingPrime (N:ℝ):ℕ := ⌈N^(1/4:ℝ)⌉₊-1

theorem compact_pair_presieve_le_rho (k D:ℕ) (N:ℝ) (hk:10^4≤k) (hD:0<D)
    (hDb:D≤2^(k^10)) (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    ∀ p∈(preSieveModulus (2^(2*k^6)) D).primeFactors,p≤compactRhoCutoff N := by
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  have hW:0<W:=preSieveModulus_pos _ _
  have hWb:W≤D*4^U:=by
    exact compact_preSieve_le U D hD
  have hW1:(1:ℝ)≤W:=by exact_mod_cast (show 1≤W by omega)
  have hD1:(1:ℝ)≤D:=by exact_mod_cast (show 1≤D by omega)
  have hk1:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
  let B:ℝ:=10^100*D*W*k
  have hBW:(W:ℝ)≤B:=by
    dsimp [B]
    calc
      (W:ℝ) = 1*1*W*1:=by ring
      _ ≤ _ := by gcongr <;> norm_num
  have hb:= compact_peng_concrete_scale k D W N hk (by positivity) (by positivity)
    (by exact_mod_cast hDb) (by exact_mod_cast hWb) hscale
  change (2:ℝ)^(k^8+4)*(log B+log ((2:ℝ)^((2:ℝ)^(10^24:ℕ)))+
    log (2+log N))≤(log N)^(1/1000:ℝ) at hb
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv:1≤log N:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hB:0≤log B:=log_nonneg (hW1.trans hBW)
  have hS:0≤log ((2:ℝ)^((2:ℝ)^(10^24:ℕ))) := log_nonneg (Real.one_le_rpow (by norm_num) (by positivity))
  have hL:0≤log (2+log N):=log_nonneg (by linarith)
  have hcoef:1≤(2:ℝ)^(k^8+4):=one_le_pow₀ (by norm_num)
  have hlogB:log B≤(log N)^(1/1000:ℝ):=by
    calc
      _ ≤ log B+log ((2:ℝ)^((2:ℝ)^(10^24:ℕ)))+log (2+log N):=by linarith
      _ ≤ (2:ℝ)^(k^8+4)*(log B+log ((2:ℝ)^((2:ℝ)^(10^24:ℕ)))+log (2+log N)) :=
        le_mul_of_one_le_left (by linarith only [hB,hS,hL]) hcoef
      _ ≤ _ := hb
  have hlogW:log (W:ℝ)≤(log N)^(1/3:ℝ):=
    (log_le_log (by linarith) hBW).trans (hlogB.trans (rpow_le_rpow_of_exponent_le hv (by norm_num)))
  have hWe:(W:ℝ)≤exp ((log N)^(1/3:ℝ)):=by
    have eq:=exp_le_exp.mpr hlogW
    rwa [exp_log (by linarith :0<(W:ℝ))] at eq
  intro p hp
  apply Nat.le_floor
  have hpW:p≤W:=Nat.le_of_dvd hW (Nat.dvd_of_mem_primeFactors hp)
  exact (by exact_mod_cast hpW : (p:ℝ)≤W).trans hWe

theorem compact_pair_cutoff_conditions (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    compactRhoCutoff N≤compactLastSiftingPrime N ∧
    2≤compactLastSiftingPrime N ∧
    10^12≤log (compactLastSiftingPrime N:ℝ) ∧
    log N/4-1≤log (compactLastSiftingPrime N:ℝ) := by
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv: (10:ℝ)^14≤log N:=(by norm_num:(10:ℝ)^14≤(2:ℝ)^1000).trans hvbig
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hN1:1<N:=by linarith [log_le_self hN.le]
  let v := log N
  let t := N^(1/4:ℝ)
  have hlogt:log t=v/4:=by dsimp [t,v];rw [Real.log_rpow hN];ring
  let Q:ℕ:=compactLastSiftingPrime N
  have ht2:2≤t:=by linarith [log_le_self (show 0≤t by positivity)]
  have hceil:0<⌈t⌉₊:=Nat.ceil_pos.mpr (by positivity)
  have hQeq:((Q:ℕ):ℝ)=(⌈t⌉₊:ℝ)-1:=by
    change ((⌈t⌉₊-1:ℕ):ℝ)=(⌈t⌉₊:ℝ)-1
    exact Nat.cast_sub (show 1≤⌈t⌉₊ by omega)
  have htf: (1:ℝ)≤Q:=by
    rw [hQeq]
    linarith [Nat.le_ceil t]
  have htQ:t≤2*(Q:ℝ):=by
    rw [hQeq]
    linarith [Nat.le_ceil t]
  have hl:=log_le_log (by positivity:t>0) htQ
  rw [log_mul (by norm_num) (by linarith : (Q:ℝ)≠0),hlogt] at hl
  have hlog2:log 2≤1:=by linarith [log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hfloor:v/4-1≤log (Q:ℝ):=by linarith
  have hlarge:10^12≤log (Q:ℝ):=by dsimp [v] at hfloor;linarith
  have hq:2≤Q:=by
    have hh:=log_le_self (Nat.cast_nonneg Q)
    exact_mod_cast (show (2:ℝ)≤Q by linarith)
  have h64:64≤v:=by dsimp [v];linarith
  have hpow:v^(1/3:ℝ)<v/4:=by
    have hroot:4<v^(2/3:ℝ):=by
      calc
        _ < (64:ℝ)^(2/3:ℝ):=by
          rw [show (64:ℝ)=4^3 by norm_num,←Real.rpow_natCast_mul (by norm_num:0≤(4:ℝ))]
          norm_num
        _ ≤ _ :=Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
    have hm:=mul_lt_mul_of_pos_right hroot (Real.rpow_pos_of_pos (by linarith :0<v) (1/3))
    rw [←Real.rpow_add (by linarith:0<v),show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one] at hm
    linarith
  have he:exp (v^(1/3:ℝ))<t:=by
    rw [←Real.exp_log (by positivity:t>0),hlogt]
    exact Real.exp_lt_exp.mpr hpow
  have he2:(compactRhoCutoff N:ℝ)<t:=(Nat.floor_le (exp_pos _).le).trans_lt he
  have hceil2:compactRhoCutoff N<⌈t⌉₊:=Nat.lt_ceil.mpr he2
  refine ⟨by change compactRhoCutoff N≤⌈t⌉₊-1;omega,hq,hlarge,hfloor⟩

#print axioms compact_pair_presieve_le_rho
#print axioms compact_pair_cutoff_conditions
end
end Erdos287.CompactPole
