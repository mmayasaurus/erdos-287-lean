import CompactPengPrimitiveSupport
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
/-- Explicit finite support for the concrete divisor weight. -/
theorem compact_joint_coefficient_support_finite (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) :
    (Function.support (compactJointRealCoefficient n u h δ N)).Finite :=by
  classical
  let B:ℕ:=⌈N⌉₊
  let S:Finset (Fin (n+2)→ℕ):=Finset.univ.image (fun d:Fin (n+2)→Fin B=>fun i=>(d i:ℕ))
  apply S.finite_toSet.subset
  intro d hd
  have hB (i:Fin (n+2)):d i<B:=by
    by_contra! hb
    have hNa:N≤(d i:ℝ):=(Nat.le_ceil N).trans (by exact_mod_cast hb)
    exact hd (compact_joint_coefficient_supported n u h δ N hh hcap hN he d i hNa)
  apply Finset.mem_image.mpr
  exact ⟨fun i=>⟨d i,hB i⟩,Finset.mem_univ _,rfl⟩
#print axioms compact_joint_coefficient_support_finite
end
end Erdos287.CompactPole
