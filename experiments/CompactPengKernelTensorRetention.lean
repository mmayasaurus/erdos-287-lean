import CompactPengKernelTensorPartition
import CompactPengKernelCutoffGeometry
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
noncomputable def tensorPartition {m n:ℕ} (u:ℝ→ℝ) (x:Fin m→ℝ)
    (h δ:ℝ) : ℝ :=
  ∑ j ∈ (Finset.univ:Finset (Fin m→Fin (n+1))).filter
    (fun j=>h*(∑ i:Fin m,(((j i:ℕ):ℝ)+1))≤δ),
      ∏ i:Fin m, cutoffCell u (j i) (x i)

theorem tensor_partition_eq_one {m n:ℕ} (u:ℝ→ℝ) (x:Fin m→ℝ)
    (h δ:ℝ)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0)
    (hx:∀ i,0≤x i ∧ x i≤n)
    (hh:0≤h)
    (hroom:h*((∑ i:Fin m,x i)+2*m)≤δ) :
    tensorPartition (n:=n) u x h δ=1 := by
  classical
  unfold tensorPartition
  rw [Finset.sum_filter]
  have hfull (j:Fin m→Fin (n+1)) :
      (if h*(∑ i:Fin m,(((j i:ℕ):ℝ)+1))≤δ then
        ∏ i:Fin m,cutoffCell u (j i) (x i) else 0)
      = ∏ i:Fin m,cutoffCell u (j i) (x i) := by
    split
    · rfl
    · rename_i hbad
      by_contra! hn
      have hne (i:Fin m) : cutoffCell u (j i) (x i)≠0 := by
        intro hi
        apply hn
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
      have hsum : (∑ i:Fin m,(((j i:ℕ):ℝ)+1))≤∑ i:Fin m,(x i+2) :=
        Finset.sum_le_sum (fun i _=>(cutoffCell_local u hu0 hu1 (hx i).1 (hne i)).1.le)
      have hsum' : ∑ i:Fin m,(x i+2)=(∑ i:Fin m,x i)+2*m:=by
        rw [Finset.sum_add_distrib]
        simp
        ring
      rw [hsum'] at hsum
      exact hbad ((mul_le_mul_of_nonneg_left hsum hh).trans hroom)
  simp_rw [hfull]
  rw [← Fintype.prod_sum (fun (i:Fin m) (j:Fin (n+1))=>cutoffCell u j (x i))]
  have h1 (i:Fin m) : ∑ j:Fin (n+1),cutoffCell u j (x i)=1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>cutoffCell u j (x i))]
    exact cutoffCell_exact_partition u n (x i) hu0 (hx i).2
  simp_rw [h1]
  simp

theorem tensor_partition_bounds {m n:ℕ} (u:ℝ→ℝ) (x:Fin m→ℝ)
    (h δ:ℝ) (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1) :
    0≤tensorPartition (n:=n) u x h δ ∧ tensorPartition (n:=n) u x h δ≤1 := by
  classical
  unfold tensorPartition
  constructor
  · exact Finset.sum_nonneg (fun j _=>Finset.prod_nonneg (fun i _=>cutoffCell_nonneg u hu h0 (j i) (x i)))
  · calc
      _ ≤ ∑ j:Fin m→Fin (n+1),∏ i:Fin m,cutoffCell u (j i) (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _=>Finset.prod_nonneg (fun i _=>cutoffCell_nonneg u hu h0 (j i) (x i)))
      _ = ∏ i:Fin m,∑ j:Fin (n+1),cutoffCell u j (x i) :=
        (Fintype.prod_sum (fun (i:Fin m) (j:Fin (n+1))=>cutoffCell u j (x i))).symm
      _ ≤ ∏ _i:Fin m,(1:ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.sum_nonneg (fun j _=>cutoffCell_nonneg u hu h0 j (x i))
        · intro i _
          rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>cutoffCell u j (x i)),cutoffCell_sum]
          exact h1 _
      _ = 1 := by simp

#print axioms tensor_partition_bounds
#print axioms tensor_partition_eq_one
end Erdos287.CompactPole
