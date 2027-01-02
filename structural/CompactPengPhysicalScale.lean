import CompactPengKernelScaledMoments
import CompactPengKernelCellShifts
import CompactPengSafeCellData
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Interval
set_option maxHeartbeats 1000000
/-- Original real physical tensor, using outer coordinates first and two
vacant coordinates last. The cutoffs at zero are handled by the measure. -/
def compactPhysicalCell (u:ℝ→ℝ) (h:ℝ) (j:ℕ) (t:ℝ):ℝ :=
  kernelSafeCell u h (compactCellA j) (compactCellC j) t

def compactPhysicalPartition (m r k:ℕ) (u:ℝ→ℝ) (h δ:ℝ) (x:Fin m→ℝ) (y:Fin r→ℝ):ℝ :=
  ∑ j∈(Finset.univ:Finset (Fin (m+r)→Fin (k+1))).filter (fun j=>h*(∑ i:Fin (m+r),(((j i:ℕ):ℝ)+1))≤δ),
    ∏ i:Fin (m+r),compactPhysicalCell u h (j i) (Fin.append x y i)

theorem compact_physical_partition_split (m r k:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hh:0<h) (hStart:∀ t≤0,u t=1) (hEnd:∀ t≥1,u t=0)
    (x:Fin m→ℝ) (y:Fin r→ℝ) (hx:∀ i,0<x i) (hy:∀ i,0<y i) :
    compactPhysicalPartition m r k u h δ x y =
    splitKernel m r k u h δ (fun i=>h⁻¹*x i+1) (fun i=>h⁻¹*y i+1) :=by
  classical
  have hx1:(fun i=>h⁻¹*x i+1)∈Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ)):=by
    intro i hi;change 1<h⁻¹*x i+1;have hp:0<h⁻¹*x i:=mul_pos (inv_pos.mpr hh) (hx i);linarith
  have hy1:(fun i=>h⁻¹*y i+1)∈Set.univ.pi (fun _:Fin r=>Ioi (1:ℝ)):=by
    intro i hi;change 1<h⁻¹*y i+1;have hp:0<h⁻¹*y i:=mul_pos (inv_pos.mpr hh) (hy i);linarith
  unfold compactPhysicalPartition splitKernel tensorPartition
  simp only [Set.indicator_of_mem hx1,Set.indicator_of_mem hy1,add_sub_cancel_right]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have happ (i:Fin (m+r)) : 0≤Fin.append x y i:=by
    refine Fin.addCases ?_ ?_ i
    · intro i;simpa only [Fin.append_left] using (hx i).le
    · intro i;simpa only [Fin.append_right] using (hy i).le
  have hcell (i:Fin (m+r)):compactPhysicalCell u h (j i) (Fin.append x y i)=cutoffCell u (j i) (Fin.append x y i/h)*(1/(1+Fin.append x y i/h)):=
    compact_cell_shifts_agree u h _ _ hh (happ i) hStart hEnd
  simp_rw [hcell]
  rw [Finset.prod_mul_distrib]
  have hC:(∏ i:Fin (m+r),cutoffCell u (j i) (Fin.append x y i/h))=
      ∏ i:Fin (m+r),cutoffCell u (j i) (Fin.append (fun z=>h⁻¹*x z) (fun z=>h⁻¹*y z) i):=by
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    refine Fin.addCases ?_ ?_ i
    · intro i;simp only [Fin.append_left];ring
    · intro i;simp only [Fin.append_right];ring
  have hI:(∏ i:Fin (m+r),1/(1+Fin.append x y i/h))=
      (∏ i:Fin r,(h⁻¹*y i+1)⁻¹)*(∏ i:Fin m,(h⁻¹*x i+1)⁻¹):=by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right,one_div]
    rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl;intro i hi;congr 1;ring
    · apply Finset.prod_congr rfl;intro i hi;congr 1;ring
  rw [hC,hI]
  ring
#print axioms compact_physical_partition_split
end
end Erdos287.CompactPole
