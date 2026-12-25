import Cascade114Data
open scoped BigOperators
namespace BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem local211 : ∀ x17 x66 : Bool, ((if x17 then 60 else 0)+(if x66 then 30 else 0))%211=0 → x17=false ∧ x66=false := by decide +kernel
theorem target211 (x : Fin 114→Bool) (h : N x=D) : (x 17)=false ∧ (x 66)=false := by
  have hr := congrArg (fun n : ℕ=>n%211) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 211 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 114=>w i%211≠0)={17,66} := by decide +kernel
  rw [hs] at hr
  have hw17 : w 17%211=60 := by decide +kernel
  have hw66 : w 66%211=30 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw17,hw66] at hr
  have hb : base%211=0 := by decide +kernel
  have hd : D%211=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local211 (x 17) (x 66) (by omega)

#print axioms target211

end BlockCascade114
