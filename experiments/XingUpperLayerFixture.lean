import XingUpperLayerPinned
open scoped BigOperators
namespace Erdos287
open Classical
set_option maxHeartbeats 1800000

/-- The first dyadic digit accepts the possibility of omitting 8.
At the next digit, pinned 4 contributes 2 modulo 4, while
optional 8 can add only 0 or 1. The combined test fails. -/
theorem xing_joint_dyadic_4_9 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 4 9) (hg:gapSafe A 4 9):
    ¬Nat.lcmUpto 9/xingOddLCM 3∣∑ n∈A,Nat.lcmUpto 9/n := by
  intro hp
  have h4:({4}:Finset ℕ)⊆A:=Finset.singleton_subset_iff.mpr hg.1
  have h:=xing_upper_layer_pinned A (Finset.Icc 4 9) {4} 4 3 9 2 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hA h4 hp
  dsimp at h
  have hlog:Nat.log 2 9=3:=by decide
  rw [hlog] at h
  have hpow:(2:ℕ)^(3-2+1)=4:=by decide
  rw [hpow] at h
  have hh:(9:ℕ)/4=2:=by decide
  rw [hh] at h
  have hF:((Finset.Icc 1 2).filter (fun j=>4*j∈({4}:Finset ℕ)))={1}:=by decide
  have hV:((Finset.Icc 1 2).filter (fun j=>4*j∈Finset.Icc 4 9))={1,2}:=by decide
  rw [hF,hV] at h
  have hd:({1,2}\{1}:Finset ℕ)={2}:=by decide
  rw [hd,Finset.sort_singleton] at h
  have hbad:¬(4-(∑ j∈({1}:Finset ℕ),Nat.lcmUpto 2/j)%4)%4∈
    xingTopModDP 4 (fun j=>Nat.lcmUpto 2/j) [2]:=by decide +kernel
  exact hbad h

theorem xing_joint_dyadic_first_digit_accepts:
    0∈xingTopModDP 2 (fun j=>1/j) [1] := by decide +kernel

#print axioms xing_joint_dyadic_4_9
#print axioms xing_joint_dyadic_first_digit_accepts
end Erdos287
