import ActualSharedGridFixtures
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- The listed signed row masses are the exact changes of the
    corresponding gap-valid masks, not merely independent data. -/
theorem fixture_a_actual_mass :
    (∑ n∈B1,(1:ℚ)/n)-(∑ n∈A1,(1:ℚ)/n)=row31a+row41a := by
  have hA : Disjoint A1 ({369,434,465}:Finset ℕ) := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have hB : Disjoint B1 ({279,310,328,492,620,779}:Finset ℕ) := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have hA' : A1∪({369,434,465}:Finset ℕ)=Finset.Icc 278 780 := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have hB' : B1∪({279,310,328,492,620,779}:Finset ℕ)=Finset.Icc 278 780 := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have ea := Finset.sum_union (f:=fun n:ℕ=>(1:ℚ)/n) hA
  have eb := Finset.sum_union (f:=fun n:ℕ=>(1:ℚ)/n) hB
  rw [hA'] at ea
  rw [hB'] at eb
  have he := ea.symm.trans eb
  have hsmall : (∑ n∈({369,434,465}:Finset ℕ),(1:ℚ)/n)-
      (∑ n∈({279,310,328,492,620,779}:Finset ℕ),(1:ℚ)/n)=row31a+row41a := by
    norm_num [row31a,row41a]
  linarith [hsmall]

theorem fixture_b_actual_mass :
    (∑ n∈B2,(1:ℚ)/n)=(∑ n∈A2,(1:ℚ)/n) := by
  have hA : Disjoint A2 ({124,186,205,434}:Finset ℕ) := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have hB : Disjoint B2 ({155,164,287,410,465}:Finset ℕ) := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have hA' : A2∪({124,186,205,434}:Finset ℕ)=Finset.Icc 123 466 := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have hB' : B2∪({155,164,287,410,465}:Finset ℕ)=Finset.Icc 123 466 := by
    first | (apply Finset.disjoint_left.mpr; intro n hn h; simp [A1,B1,A2,B2] at hn h; omega) | (ext n; simp [A1,B1,A2,B2] <;> omega)
  have ea := Finset.sum_union (f:=fun n:ℕ=>(1:ℚ)/n) hA
  have eb := Finset.sum_union (f:=fun n:ℕ=>(1:ℚ)/n) hB
  rw [hA'] at ea
  rw [hB'] at eb
  have he := ea.symm.trans eb
  have hsmall : (∑ n∈({124,186,205,434}:Finset ℕ),(1:ℚ)/n)=
      (∑ n∈({155,164,287,410,465}:Finset ℕ),(1:ℚ)/n) := by norm_num
  linarith [hsmall]

#print axioms fixture_a_actual_mass
#print axioms fixture_b_actual_mass
end Erdos287
