import Cascade114Data
open scoped BigOperators
namespace BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem target529 (x : Fin 114→Bool) (h : N x=D) : x 92=false := by
  have hr := congrArg (fun n : ℕ=>n%23) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 23 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 114=>w i%23≠0)={92} := by decide +kernel
  rw [hs] at hr
  have hw : w 92%23=7 := by decide +kernel
  simp only [Finset.sum_singleton,hw] at hr
  have hb : base%23=0 := by decide +kernel
  have hd : D%23=0 := by decide +kernel
  rw [hb,hd] at hr
  cases hx : x 92 <;> simp [hx] at hr ⊢

#print axioms target529

end BlockCascade114
