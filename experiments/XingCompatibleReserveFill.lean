import XingShortForbiddenCube
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Insertion of any smooth reserve mass preserves the full high quotient.
This avoids changing an already compatible pattern into an arbitrary
parity baseline. -/
theorem xing_grid_union_compat (A S:Finset ℕ) (Y M:ℕ)
    (hY:Y≤M) (hS:∀ n∈S,0<n∧n∣xingOddLCM Y)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A∪S,Nat.lcmUpto M/n := by
  let Q:=xingOddLCM Y
  let D:=Nat.lcmUpto M
  let C:=D/Q
  have hQ:0<Q:=xing_odd_lcm_pos _
  have hDQ:Q∣D:=xing_odd_lcm_dvd_full Y M hY
  have hC:0<C:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hDQ) hQ
  have hEq:C*Q=D:=Nat.div_mul_cancel hDQ
  have he:A∪S=A∪(S\A):=by ext n;simp
  rw [he,Finset.sum_union (Finset.disjoint_left.mpr (fun n hn h=> (Finset.mem_sdiff.mp h).2 hn))]
  apply Nat.dvd_add hp
  apply Finset.dvd_sum
  intro n hn
  obtain ⟨hn0,hnd⟩:=hS n (Finset.mem_sdiff.mp hn).1
  have hDQ':n∣D:=hnd.trans hDQ
  refine ⟨Q/n,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hn0
  rw [Nat.div_mul_cancel hDQ',Nat.mul_assoc,Nat.div_mul_cancel hnd,hEq]

/-- Filling all reserve sites preserves compatibility and produces a
clear deletion cube if the neighbors were already selected. No condition
on whether the smooth odd sites themselves were in the seed is needed. -/
theorem xing_grid_fill_clear (A S:Finset ℕ) (a M Y:ℕ)
    (hY:Y≤M) (hg:gapSafe A a M)
    (hS:∀ n∈S,0<n∧n∣xingOddLCM Y∧a<n∧n<M∧n-1∈A∧n+1∈A)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    gapSafe (A∪S) a M ∧ (∀ n∈S,ClearSite (A∪S) a M n) ∧
      Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A∪S,Nat.lcmUpto M/n := by
  refine ⟨⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,?_⟩,?_,?_⟩
  · intro i hi hj
    exact (hg.2.2 i hi hj).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  · intro n hn
    obtain ⟨_,_,ha,hm,hl,hr⟩:=hS n hn
    exact ⟨ha,hm,Finset.mem_union_right _ hn,Finset.mem_union_left _ hl,Finset.mem_union_left _ hr⟩
  · exact xing_grid_union_compat A S Y M hY (fun n hn=>⟨(hS n hn).1,(hS n hn).2.1⟩) hp

#print axioms xing_grid_union_compat
#print axioms xing_grid_fill_clear
end
end Erdos287
