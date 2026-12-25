import Cascade114Data
open scoped BigOperators
namespace BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem local53 : ∀ x6 x17 x31 x55 x92 x105 : Bool, ((if x6 then 22 else 0)+(if x17 then 43 else 0)+(if x31 then 8 else 0)+(if x55 then 36 else 0)+(if x92 then 49 else 0)+(if x105 then 6 else 0))%53=9 → x17=false → x92=true := by decide +kernel
theorem target53 (x : Fin 114→Bool) (h : N x=D) : (x 17)=false → (x 92)=true := by
  have hr := congrArg (fun n : ℕ=>n%53) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 53 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 114=>w i%53≠0)={6,17,31,55,92,105} := by decide +kernel
  rw [hs] at hr
  have hw6 : w 6%53=22 := by decide +kernel
  have hw17 : w 17%53=43 := by decide +kernel
  have hw31 : w 31%53=8 := by decide +kernel
  have hw55 : w 55%53=36 := by decide +kernel
  have hw92 : w 92%53=49 := by decide +kernel
  have hw105 : w 105%53=6 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw6,hw17,hw31,hw55,hw92,hw105] at hr
  have hb : base%53=44 := by decide +kernel
  have hd : D%53=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local53 (x 6) (x 17) (x 31) (x 55) (x 92) (x 105) (by omega)

#print axioms target53

end BlockCascade114
