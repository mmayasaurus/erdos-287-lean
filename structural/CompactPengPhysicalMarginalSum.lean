import CompactPengPhysicalMarginal
import CompactPengPhysicalScale
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Interval
set_option maxHeartbeats 1000000
/-- All admissible tensor terms integrate into their exact primitive
products with no error or loss of cross terms. -/
theorem compact_physical_marginal_sum (m r k:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hh:0<h) (hcap:(k+1:ℝ)*h≤1) (hu:Continuous u) (hStart:∀ t≤0,u t=1)
    (hEnd:∀ t≥1,u t=0) (x:Fin m→ℝ) :
    (∫ y:Fin r→ℝ,compactPhysicalPartition m r k u h δ x y
       ∂Measure.pi (fun _:Fin r=>volume.restrict (Ioi (0:ℝ)))) =
    ∑ j∈(Finset.univ:Finset (Fin (m+r)→Fin (k+1))).filter (fun j=>h*(∑ i:Fin (m+r),(((j i:ℕ):ℝ)+1))≤δ),
      (∏ i:Fin m,compactPhysicalCell u h (j (Fin.castAdd r i)) (x i)) *
      (∏ i:Fin r,kernelExtPrimitive (compactPhysicalCell u h (j (Fin.natAdd m i))) u h 1 0) :=by
  classical
  let A:Finset (Fin (m+r)→Fin (k+1)):=(Finset.univ).filter (fun j=>h*(∑ i:Fin (m+r),(((j i:ℕ):ℝ)+1))≤δ)
  let f : Fin (k+1)→ℝ→ℝ:=fun j=>compactPhysicalCell u h j
  have hcont (j:Fin (k+1)):Continuous (f j):=(kernel_safe_cell_smooth u h _ _ 0 hh (contDiff_zero.mpr hu) hEnd).continuous
  have hend (j:Fin (k+1)):∀ t≥1,f j t=0:=by
    have hc:((k+1:ℕ):ℝ)*h≤1:=by simpa using hcap
    obtain ⟨ha,hb⟩:=compact_cell_shifts_endpoint (k+1) h hh j hc
    exact compact_safe_cell_end u h (compactCellA j) (compactCellC j) 1 hh hEnd ha hb
  have hSupp (j:Fin (k+1)):HasCompactSupport (f j):=by
    apply (isCompact_Icc (a := -h/2) (b := 1)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hn
    have hz:f j t=0:=by
      by_cases ht':t≤-h/2
      · exact kernel_safe_cell_zero_left u h _ _ t hh hEnd ht'
      · exact hend j t (by by_contra! hl;exact hn ⟨by linarith,hl.le⟩)
    exact ht hz
  have hI (j:Fin (m+r)→Fin (k+1)):Integrable (fun y:Fin r→ℝ=>∏ i:Fin (m+r),f (j i) (Fin.append x y i))
      (Measure.pi (fun _:Fin r=>volume.restrict (Ioi (0:ℝ)))):=by
    simp_rw [Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    exact (Integrable.fintype_prod (μ:=fun _:Fin r=>volume.restrict (Ioi (0:ℝ))) (fun i=>(hcont (j (Fin.natAdd m i))).integrable_of_hasCompactSupport (hSupp _) |>.integrableOn)).const_mul _
  unfold compactPhysicalPartition
  rw [integral_finsetSum A (fun j _=>hI j)]
  apply Finset.sum_congr rfl
  intro j hj
  apply compact_physical_marginal_term m r (fun i=>f (j i)) (fun i=>kernelExtPrimitive (f (j i)) u h 1 0)
  intro i
  exact compact_primitive_zero_integral (f (j (Fin.natAdd m i))) u h 1 hh (by norm_num) hStart (hcont _) (hend _)
#print axioms compact_physical_marginal_sum
end
end Erdos287.CompactPole
