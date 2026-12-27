import GapVertexPerturbation
open scoped BigOperators
namespace Erdos287

/-- Finitely many nonnegative slack inequalities that are strictly
slack whenever their perturbation is nonzero admit a common
positive rational step. -/
theorem finite_slack_margin {I:Type*} (S:Finset I) (s v:I→ℚ)
    (hs:∀ i∈S,0≤s i)
    (hp:∀ i∈S,v i≠0→0<s i):
    ∃ eps:ℚ,0<eps∧∀ i∈S,eps*|v i|≤s i:=by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨e,he,hb⟩:=ih (fun j hj=>hs j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hp j (Finset.mem_insert_of_mem hj))
    by_cases h:v i=0
    · refine ⟨e,he,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hh
      · simpa [h] using hs j (Finset.mem_insert_self _ _)
      · exact hb j hh
    · have ha:0 < |v i|:=abs_pos.mpr h
      have hsi:=hp i (Finset.mem_insert_self _ _) h
      let f:=min e (s i / |v i|)
      have hf:0<f:=lt_min he (div_pos hsi ha)
      refine ⟨f,hf,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hh
      · have hh:=mul_le_mul_of_nonneg_right (min_le_right e (s j / |v j|)) ha.le
        rw [div_mul_cancel₀ _ ha.ne'] at hh
        exact hh
      · exact (mul_le_mul_of_nonneg_right (min_le_left e (s i / |v i|)) (abs_nonneg _)).trans (hb j hh)

theorem gap_direction_exists_step (n:ℕ) (x v:ℕ→ℚ)
    (hx:∀ j<n,0≤x j∧x j≤1)
    (hg:∀ j,j+1<n→1≤x j+x (j+1))
    (hbox:∀ j<n,x j=0∨x j=1→v j=0)
    (htight:∀ j,j+1<n→x j+x (j+1)=1→v j+v (j+1)=0):
    ∃ eps:ℚ,0<eps∧
      (∀ j<n,0≤x j+eps*v j∧x j+eps*v j≤1∧0≤x j-eps*v j∧x j-eps*v j≤1)∧
      (∀ j,j+1<n→1≤(x j+eps*v j)+(x (j+1)+eps*v (j+1))∧
        1≤(x j-eps*v j)+(x (j+1)-eps*v (j+1))):=by
  obtain ⟨e,he,hb⟩:=finite_slack_margin (Finset.range n) (fun j=>min (x j) (1-x j)) v
    (fun j hj=>le_min (hx j (Finset.mem_range.mp hj)).1 (by have hh:=(hx j (Finset.mem_range.mp hj)).2;linarith))
    (by
      intro j hj hv
      have h:=hx j (Finset.mem_range.mp hj)
      have h':¬(x j=0∨x j=1):=fun hh=>hv (hbox j (Finset.mem_range.mp hj) hh)
      exact lt_min (lt_of_le_of_ne h.1 (by tauto)) (sub_pos.mpr (lt_of_le_of_ne h.2 (by tauto))))
  obtain ⟨f,hf,hg'⟩:=finite_slack_margin (Finset.range (n-1))
    (fun j=>x j+x (j+1)-1) (fun j=>v j+v (j+1))
    (fun j hj=>sub_nonneg.mpr (hg j (by have :=Finset.mem_range.mp hj;omega)))
    (by
      intro j hj hv
      have h:=hg j (by have :=Finset.mem_range.mp hj;omega)
      have hne:x j+x (j+1)≠1:=fun hh=>hv (htight j (by have :=Finset.mem_range.mp hj;omega) hh)
      linarith [lt_of_le_of_ne h (Ne.symm hne)])
  let g:=min e f
  refine ⟨g,lt_min he hf,gap_direction_perturb n x v g (lt_min he hf) hx hg ?_ ?_⟩
  · intro j hj
    exact (mul_le_mul_of_nonneg_right (min_le_left e f) (abs_nonneg _)).trans (hb j (Finset.mem_range.mpr hj))
  · intro j hj
    exact (mul_le_mul_of_nonneg_right (min_le_right e f) (abs_nonneg _)).trans (hg' j (Finset.mem_range.mpr (by omega)))
#print axioms finite_slack_margin
#print axioms gap_direction_exists_step
end Erdos287
