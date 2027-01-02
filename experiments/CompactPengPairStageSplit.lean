import CompactPengPairCutoff
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def compactMiddleScale (N:ℝ):ℝ:=N^(1/(10:ℝ)^18)
def compactSiftingPrimes (N:ℝ):Finset ℕ:=(Ioc (compactRhoCutoff N) (compactLastSiftingPrime N)).filter Nat.Prime
def compactSmallStage (N:ℝ):Finset ℕ:=(compactSiftingPrimes N).filter (fun p=>(p:ℝ)<compactMiddleScale N)
def compactLargeStage (N:ℝ):Finset ℕ:=(compactSiftingPrimes N).filter (fun p:ℕ=>compactMiddleScale N≤(p:ℝ))

theorem compact_stage_split (N:ℝ):
    (∏ p∈compactSmallStage N,(1-1/((p:ℝ)-1)))*
    (∏ p∈compactLargeStage N,(1-1/((p:ℝ)-1)))=
      compactPairSurvivalProduct (compactRhoCutoff N) (compactLastSiftingPrime N):=by
  unfold compactSmallStage compactLargeStage compactPairSurvivalProduct
  have H:(compactSiftingPrimes N).filter (fun p:ℕ=>compactMiddleScale N≤(p:ℝ))=
      (compactSiftingPrimes N).filter (fun p:ℕ=>¬(p:ℝ)<compactMiddleScale N):=by ext p;simp only [Finset.mem_filter,not_lt]
  rw [H,Finset.prod_filter_mul_prod_filter_not]
  rfl

theorem compact_stage_disjoint (N:ℝ):Disjoint (compactSmallStage N) (compactLargeStage N):=by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (not_lt_of_ge (Finset.mem_filter.mp hq).2) (Finset.mem_filter.mp hp).2

theorem compact_middle_scale_bounds (k:ℕ) (N:ℝ) (hk:26≤k)
    (hN:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    10^12≤compactRhoCutoff N ∧ (compactRhoCutoff N:ℝ)<compactMiddleScale N ∧
      compactMiddleScale N<N^(1/4:ℝ) :=by
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hN
  have hv: (10:ℝ)^60≤log N:=(by norm_num:(10:ℝ)^60≤2^1000).trans hvbig
  have hv0:0<log N:=lt_of_lt_of_le (by positivity:(0:ℝ)<10^60) hv
  have hN0:0<N:=lt_of_lt_of_le (by positivity) hN
  have hN1:1<N:=(Real.log_pos_iff hN0.le).mp hv0
  let H:ℝ:=(log N)^(1/3:ℝ)
  have hH:0≤H:=Real.rpow_nonneg hv0.le _
  have hc:H^3=log N:=by dsimp [H];rw [←Real.rpow_mul_natCast hv0.le];norm_num
  have hbase:((10:ℝ)^20)^3≤H^3:=by rw [hc];norm_num at hv ⊢;exact hv
  have hlarge:(10:ℝ)^20≤H:=(pow_le_pow_iff_left₀ (by positivity) hH (by decide:3≠0)).mp hbase
  have hsmall:H<log N/(10:ℝ)^18:=by
    apply (lt_div_iff₀ (by positivity : 0<(10:ℝ)^18)).mpr
    have hH0:0<H:=by linarith
    have hsq:(10:ℝ)^18<H^2:=by nlinarith [sq_nonneg (H-10^20)]
    nlinarith only [mul_lt_mul_of_pos_left hsq hH0,hc]
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_floor
    have he:=Real.add_one_le_exp H
    change ((10^12:ℕ):ℝ)≤exp H
    norm_num
    linarith
  · unfold compactMiddleScale
    apply (Nat.floor_le (Real.exp_pos H).le).trans_lt
    rw [Real.rpow_def_of_pos hN0]
    exact Real.exp_lt_exp.mpr (by convert hsmall using 1 <;> ring)
  · exact Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)

theorem compact_stage_members (k:ℕ) (N:ℝ) (hk:26≤k)
    (hN:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    (∀ p∈compactSmallStage N,p.Prime∧2<p∧(p:ℝ)<compactMiddleScale N)∧
    (∀ p∈compactLargeStage N,p.Prime∧2<p∧compactMiddleScale N≤(p:ℝ)):=by
  have hR:10^12≤compactRhoCutoff N:=(compact_middle_scale_bounds k N hk hN).1
  constructor <;> intro p hp
  · obtain ⟨hs,hm⟩:=Finset.mem_filter.mp hp
    obtain ⟨hr,hp'⟩:=Finset.mem_filter.mp hs
    refine ⟨hp',?_,hm⟩
    have h:compactRhoCutoff N<p:=(Finset.mem_Ioc.mp hr).1
    omega
  · obtain ⟨hs,hm⟩:=Finset.mem_filter.mp hp
    obtain ⟨hr,hp'⟩:=Finset.mem_filter.mp hs
    refine ⟨hp',?_,hm⟩
    have h:compactRhoCutoff N<p:=(Finset.mem_Ioc.mp hr).1
    omega
#print axioms compact_stage_split
#print axioms compact_stage_disjoint
#print axioms compact_middle_scale_bounds
#print axioms compact_stage_members
end
end Erdos287.CompactPole
