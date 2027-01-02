import CompactPengActualPoleMoment
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
theorem compact_zero_physical_marginal (n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hu:Continuous u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0) (v:Fin (n+2)→ℝ):
    (∑ j∈compactJointAdmissible n h δ,∏ i:Fin (n+2), (compactPhysicalCell u h (j i) (v i):ℂ))=
       ((∫ y:Fin 0→ℝ,compactPhysicalPartition (n+2) 0 (n+1) u h δ v y ∂Measure.pi (fun _:Fin 0=>volume.restrict (Ioi (0:ℝ)))):ℂ):=by
  rw [integral_complex_ofReal,compact_physical_marginal_sum (n+2) 0 (n+1) u h δ hh (by push_cast;linarith [hcap]) hu hs he v]
  unfold compactJointAdmissible
  simp only [Nat.add_zero,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  rfl
#print axioms compact_zero_physical_marginal
end
end Erdos287.CompactPole
