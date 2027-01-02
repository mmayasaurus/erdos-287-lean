import CompactPengPrimitiveMassBudget
import CompactPengZeroCountExpansion
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_zero_product_support (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0)
    (d:Fin (n+2)→ℕ) (hpos:∀ i,0<d i)
    (hd:compactJointRealCoefficient n u h δ N d≠0) :
    ((∏ i,d i:ℕ):ℝ)≤N^δ:=by
  unfold compactJointRealCoefficient at hd
  obtain ⟨j,hj,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hd
  have hbudget:h*(∑ i:Fin (n+2),(((j i:ℕ):ℝ)+1))≤δ:=(Finset.mem_filter.mp hj).2
  have hloc(i:Fin (n+2)):Real.log (d i)/Real.log N≤h*(((j i:ℕ):ℝ)+1):=by
    have hnz:=Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
    have hcell:kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 (Real.log (d i)/Real.log N)≠0:=by
      intro z;exact hnz (by rw [z,mul_zero])
    have hj':(((j i:ℕ):ℝ)+1)*h≤1:=by
      have hle:((j i:ℕ):ℝ)+1≤n+2:=by exact_mod_cast Nat.succ_le_of_lt (j i).isLt
      exact (mul_le_mul_of_nonneg_right hle hh.le).trans hcap
    by_contra! hz
    exact hcell (compact_cell_primitive_zero_local u h _ (j i) hh hs he (by linarith) hj')
  have hmul:∑ i,Real.log (d i)/Real.log N≤δ:=by
    calc
      _≤∑ i,h*(((j i:ℕ):ℝ)+1):=Finset.sum_le_sum (fun i _=>hloc i)
      _≤_:=by rw [←Finset.mul_sum];exact hbudget
  have hlog:Real.log ((∏ i,d i:ℕ):ℝ)≤δ*Real.log N:=by
    rw [Nat.cast_prod,Real.log_prod (fun i _=>Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos i)))]
    rw [←Finset.sum_div] at hmul
    exact (div_le_iff₀ (Real.log_pos hN)).mp hmul
  exact Real.le_rpow_of_log_le (by positivity) hlog

theorem compact_zero_coefficient_abs_le_one (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u)
    (d:Fin (n+2)→ℕ) (hpos:∀ i,0<d i):
    |compactJointRealCoefficient n u h δ N d|≤1:=by
  classical
  let A:=compactJointAdmissible n h δ
  let J:Fin (n+2)→ℝ:=fun j=>∫ x in (0:ℝ)..1,compactPhysicalCell u h j x
  let w:(Fin (n+2)→Fin (n+2))→Fin (n+2)→ℝ:=fun j i=>
    (ArithmeticFunction.moebius (d i):ℝ)*kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 (Real.log (d i)/Real.log N)
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have hJ(j:Fin (n+2)):0≤J j:=by
    have h:=compact_primitive_mass_bounds u h 0 j hh hcap' le_rfl hu h0 hs he hc
    exact h.1.trans h.2
  have hlog(i:Fin (n+2)):0≤Real.log (d i)/Real.log N:=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤d i from hpos i))) (Real.log_pos hN).le
  have hw(j:Fin (n+2)→Fin (n+2))(i:Fin (n+2)):|w j i|≤J (j i):=by
    unfold w
    have hmu:|(ArithmeticFunction.moebius (d i):ℝ)|≤1:=by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d i)
    have hB:=compact_primitive_mass_bounds u h _ (j i) hh hcap' (hlog i) hu h0 hs he hc
    rw [abs_mul,abs_of_nonneg hB.1]
    exact (mul_le_of_le_one_left hB.1 hmu).trans hB.2
  change |∑ j∈A,∏ i,w j i|≤1
  calc
    _≤∑ j∈A,|∏ i,w j i|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ j∈A,∏ i,J (j i):=Finset.sum_le_sum fun j _=>by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _=>abs_nonneg _) (fun i _=>hw j i)
    _≤∑ j:Fin (n+2)→Fin (n+2),∏ i,J (j i):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>Finset.prod_nonneg (fun i _=>hJ _))
    _=(∑ j:Fin (n+2),J j)^(n+2):=by
      rw [←show (∏ i:Fin (n+2),∑ j:Fin (n+2),J j) = (∑ j:Fin (n+2)→Fin (n+2),∏ i,J (j i)) by simpa only [Fintype.piFinset_univ] using Finset.prod_univ_sum (fun _ : Fin (n+2)=>(Finset.univ:Finset (Fin (n+2)))) (fun _ j=>J j)]
      simp
    _≤1:=pow_le_one₀ (Finset.sum_nonneg (fun j _=>hJ j)) (compact_primitive_mass_sum u h hh hu h0 h1 hs he hc)
#print axioms compact_zero_product_support
#print axioms compact_zero_coefficient_abs_le_one
end
end Erdos287.CompactPole
