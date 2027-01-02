import CompactPengLargeStageSupport
import CompactPengSelbergCoeffCard
namespace Erdos287.CompactPole
noncomputable section
open Finset Real Chen.LinearSieve Erdos287.Selberg
set_option maxHeartbeats 1000000

def compactActualUpperWeight (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N) (m:ℕ):ℝ:=
  squareWeight (compactSmallSieve k N hk hscale) (compactSelbergLevel N) m *
    rosserEval (compactLargeStage N) (fun p=>if p∣m then 1 else 0) ⌈N^(1/4:ℝ)⌉₊ true (compactRosserLevel N)

theorem compact_actual_upper_weight_prime (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N) (m:ℕ):
    0≤compactActualUpperWeight k N hk hscale m ∧
    (m.Prime→N<(m:ℝ)→1≤compactActualUpperWeight k N hk hscale m):=by
  have hN:1<N:=(by norm_num:(1:ℝ)<2).trans_le
    (by linarith only [compact_peng_inner_ge k N (by omega) hscale])
  let S:=compactSmallSieve k N hk hscale
  let P:=compactLargeStage N
  let Z:=⌈N^(1/4:ℝ)⌉₊
  have hZ:∀ p∈compactSiftingPrimes N,(p:ℝ)<N:=by
    intro p hp
    have H:= (mem_Ioc.mp (mem_filter.mp hp).1).2
    have ht:0<N^(1/4:ℝ):=by positivity
    have hc:0<⌈N^(1/4:ℝ)⌉₊:=Nat.ceil_pos.mpr ht
    have hl:p<⌈N^(1/4:ℝ)⌉₊:=by unfold compactLastSiftingPrime at H;omega
    exact (Nat.lt_ceil.mp hl).trans ((rpow_lt_rpow_of_exponent_lt hN (by norm_num:(1/4:ℝ)<1)).trans_eq (rpow_one N))
  have hg:∀ p∈P,0≤(if p∣m then (1:ℝ) else 0)∧(if p∣m then (1:ℝ) else 0)≤1:=by intro p hp;split_ifs <;> norm_num
  have hb:0≤rosserEval P (fun p=>if p∣m then 1 else 0) Z true (compactRosserLevel N):=
    (sieveProduct_nonneg P _ Z (fun p hp=>(hg p hp).2)).trans (rosserEval_bounds P _ hg Z _).2
  refine ⟨mul_nonneg (squareWeight_nonneg _ _ _) hb,?_⟩
  intro hm hmN
  have hsmall:∀ p∈compactSmallStage N,p≠m:=by intro p hp h;subst p;exact (not_lt_of_ge hmN.le) (hZ m (mem_filter.mp hp).1)
  have hlarge:∀ p∈P,¬p∣m:=by
    intro p hp h
    have hprime:=(compact_stage_members k N hk hscale).2 p hp |>.1
    have he: p=m:=(Nat.dvd_prime hm).mp h |>.resolve_left hprime.ne_one
    subst p
    exact (not_lt_of_ge hmN.le) (hZ m (mem_filter.mp hp).1)
  have hcop:m.Coprime S.prodPrimes:=by
    change m.Coprime (∏ p∈compactSmallStage N,p)
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes hm ((compact_stage_members k N hk hscale).1 p hp |>.1)).mpr (Ne.symm (hsmall p hp))
  have hR:= (compact_selberg_level_scales k N hk hscale).1
  have hsq:=squareWeight_coprime S (R:=compactSelbergLevel N) (by omega) hm.pos hcop
  change 1≤squareWeight S (compactSelbergLevel N) m*rosserEval P _ Z true _
  rw [hsq,one_mul]
  have hs:sieveProduct P (fun p=>if p∣m then 1 else 0) Z=1:=by
    unfold sieveProduct
    apply prod_eq_one
    intro p hp
    by_cases h:p∈P
    · simp [h,hlarge p h]
    · simp [h]
  calc
    1=sieveProduct P (fun p=>if p∣m then 1 else 0) Z:=hs.symm
    _≤_:=(rosserEval_bounds P _ hg Z _).2
#print axioms compact_actual_upper_weight_prime
end
end Erdos287.CompactPole
