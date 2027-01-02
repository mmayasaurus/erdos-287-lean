-- The product-height support argument follows Peng's SmallJoint/SmallJoint.lean.
import CompactPengConcreteFullTupleMoment
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_cell_primitive_zero_local (u:ℝ→ℝ) (h t:ℝ) (j:ℕ) (hh:0<h)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (ht:((j:ℝ)+1)*h≤t)
    (hb:((j:ℝ)+1)*h≤1) :
    kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t=0:=by
  have ht0:0≤t:=(by positivity:0≤((j:ℝ)+1)*h).trans ht
  have hZ:∀ x≥((j:ℝ)+1)*h,compactPhysicalCell u h j x=0:=by
    intro x hx
    have hx0:0≤x:=(by positivity:0≤((j:ℝ)+1)*h).trans hx
    rw [compactPhysicalCell,compact_cell_shifts_agree u h x j hh hx0 hs he]
    have hlocal:cutoffCell u j (x/h)=0:=by
      by_contra hz
      have h:= (cutoffCell_local u hs he (div_nonneg hx0 hh.le) hz).2
      exact (not_lt_of_ge ((le_div_iff₀ hh).mpr hx)) h
    simp [hlocal]
  have hI:(∫ x in t..1,compactPhysicalCell u h j x)=∫ x in t..1,(0:ℝ):=by
    apply intervalIntegral.integral_congr
    intro x hx
    apply hZ
    exact (le_min ht hb).trans hx.1
  simp [kernelExtPrimitive,hI]

theorem compact_marked_product_support (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ)
    (ha:0<a) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0)
    (d:Fin (n+2)→ℕ)
    (hpos:∀ i,0<d i)
    (hd:compactMarkedRealCoefficient (compactJointOrder n) u a h N (compactJointAdmissible n h δ) d≠0) :
    ((∏ i,d i:ℕ):ℝ)≤N^(δ+2*a) :=by
  classical
  let e:=compactJointOrder n
  let A:=compactJointAdmissible n h δ
  let b:=e (.inl 1)
  let c:=e (.inl 0)
  have h1:d c=1:=by
    by_contra h
    apply hd
    unfold compactMarkedRealCoefficient
    rw [if_neg h]
  have haux:compactSmallProfile u a (Real.log (d b)/Real.log N)≠0:=by
    intro h
    apply hd
    unfold compactMarkedRealCoefficient
    rw [if_pos h1,h,mul_zero,zero_mul]
  have hbound:Real.log (d b)/Real.log N<2*a:=by
    by_contra! h
    have ht:1≤(Real.log (d b)/Real.log N)/a-1:=by
      have hh:2≤(Real.log (d b)/Real.log N)/a:=(le_div_iff₀ ha).2 (by linarith)
      linarith
    exact haux (by unfold compactSmallProfile;rw [he _ ht,mul_zero])
  let w:(Fin (n+2)→Fin (n+2))→Fin (n+2)→ℝ:=fun j i=>
    if i=c∨i=b then kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 0
    else (ArithmeticFunction.moebius (d i):ℝ)*kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 (Real.log (d i)/Real.log N)
  have hSum:(∑ j∈A,∏ i,w j i)≠0:=by
    intro hz
    apply hd
    unfold compactMarkedRealCoefficient
    rw [if_pos h1]
    change _*(∑ j∈A,∏ i,w j i)=0
    rw [hz,mul_zero]
  obtain ⟨j,hj,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hSum
  have hbudget:h*(∑ i:Fin (n+2),(((j i:ℕ):ℝ)+1))≤δ:=(Finset.mem_filter.mp hj).2
  have hloc (i:Fin (n+2)): Real.log (d i)/Real.log N≤h*(((j i:ℕ):ℝ)+1)+(if i=b then 2*a else 0):=by
    by_cases hc:i=c
    · subst i
      rw [h1]
      simp only [Nat.cast_one,Real.log_one,zero_div]
      split <;> positivity
    · by_cases hb:i=b
      · subst i
        rw [if_pos rfl]
        have hz:0≤h*(((j b:ℕ):ℝ)+1):=by positivity
        linarith
      · rw [if_neg hb,add_zero]
        have hnz:=Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
        have hcell:kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 (Real.log (d i)/Real.log N)≠0:=by
          intro h;exact hnz (by simp [w,hc,hb,h])
        have hj':(((j i:ℕ):ℝ)+1)*h≤1:=by
          have hle:((j i:ℕ):ℝ)+1≤n+2:=by exact_mod_cast Nat.succ_le_of_lt (j i).isLt
          exact (mul_le_mul_of_nonneg_right hle hh.le).trans hcap
        by_contra! hz
        exact hcell (compact_cell_primitive_zero_local u h _ (j i) hh hs he (by linarith) hj')
  have hmul:∑ i,Real.log (d i)/Real.log N≤δ+2*a:=by
    calc
      _≤∑ i,(h*(((j i:ℕ):ℝ)+1)+(if i=b then 2*a else 0)):=Finset.sum_le_sum (fun i _=>hloc i)
      _=h*(∑ i:Fin (n+2),(((j i:ℕ):ℝ)+1))+2*a:=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp
      _≤_:=by linarith
  have hlog:Real.log ((∏ i,d i:ℕ):ℝ)≤(δ+2*a)*Real.log N:=by
    rw [Nat.cast_prod,Real.log_prod (fun i _=>Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos i)))]
    rw [←Finset.sum_div] at hmul
    exact (div_le_iff₀ (Real.log_pos hN)).mp hmul
  exact Real.le_rpow_of_log_le (by positivity) hlog
#print axioms compact_cell_primitive_zero_local
#print axioms compact_marked_product_support
end
end Erdos287.CompactPole
