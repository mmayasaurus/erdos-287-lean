import GapNominations
import GapSafePackedRows
open scoped BigOperators
/-- Distinct candidate additions are sufficient to avoid used sites and
previous signed differences. 3j forbidden choices at step j. -/
theorem remote_pair_avoid {G : Type*} [AddCommGroup G] [DecidableEq G]
    (O used : Finset ℕ) (v : ℕ→G) (a : G) (C : Finset G) (j : ℕ)
    (hv : Set.InjOn v (↑O:Set ℕ))
    (hu : used.card≤j) (hC : C.card≤j)
    (hsize : 3*j<O.card) :
    ∃ o∈O,o∉used ∧ v o-a∉C ∧ -(v o-a)∉C := by
  classical
  let B := O.filter fun o=>v o-a∈C
  let D := O.filter fun o=>-(v o-a)∈C
  have hB : B.card≤C.card := by
    have hi : Set.InjOn (fun o=>v o-a) (↑B:Set ℕ) := by
      intro i hi j hj he
      exact hv (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (sub_left_injective he)
    rw [←Finset.card_image_of_injOn hi]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hi).2
  have hD : D.card≤C.card := by
    have hi : Set.InjOn (fun o=>-(v o-a)) (↑D:Set ℕ) := by
      intro i hi j hj he
      exact hv (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (sub_left_injective (neg_injective he))
    rw [←Finset.card_image_of_injOn hi]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hi).2
  have hh := Finset.card_union_le (used∪B) D
  have h₂ := Finset.card_union_le used B
  have hlt : (used∪B∪D).card<O.card := by omega
  obtain ⟨o,ho,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨o,ho,?_,?_,?_⟩
  · intro h; exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  · intro h; exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho,h⟩)))
  · intro h; exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho,h⟩))
#print axioms remote_pair_avoid

/-- Greedy matching with signed differences distinct up to sign. -/
theorem remote_distinct_matching {G : Type*} [AddCommGroup G] [DecidableEq G]
    (R O : Finset ℕ) (v : ℕ→G) (k : ℕ)
    (hv : Set.InjOn v (↑O:Set ℕ))
    (hR : k≤R.card) (hO : 3*k≤O.card+2) :
    ∃ M : Finset (ℕ×ℕ),M.card=k ∧
      (∀ x∈M,x.1∈R ∧ x.2∈O) ∧
      Set.InjOn Prod.fst (↑M : Set (ℕ×ℕ)) ∧
      Set.InjOn Prod.snd (↑M : Set (ℕ×ℕ)) ∧
      (∀ x∈M,∀ y∈M,x≠y →
        v x.2-v x.1≠v y.2-v y.1 ∧ v x.2-v x.1≠ -(v y.2-v y.1)) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨M,hMc,hM,hi1,hi2,hdiff⟩ := ih (by omega) (by omega)
    have hfc : (M.image Prod.fst).card=k := by rw [Finset.card_image_of_injOn hi1,hMc]
    have hsc : (M.image Prod.snd).card=k := by rw [Finset.card_image_of_injOn hi2,hMc]
    obtain ⟨r,hr,hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (M.image Prod.fst).card<R.card by omega)
    let C := M.image fun y=> v y.2-v y.1
    have hCc : C.card≤k := Finset.card_image_le.trans hMc.le
    obtain ⟨o,ho,hon,hc,hd⟩ := remote_pair_avoid O (M.image Prod.snd) v (v r) C k hv hsc.le hCc (by omega)
    have hnot : (r,o)∉M := fun h=>hrn (Finset.mem_image.mpr ⟨(r,o),h,rfl⟩)
    refine ⟨insert (r,o) M,by rw [Finset.card_insert_of_notMem hnot,hMc],?_,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨hr,ho⟩
      · exact hM x hx
    · intro x hx y hy he
      rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · rfl
      · exact False.elim (hrn (Finset.mem_image.mpr ⟨y,hy,he.symm⟩))
      · exact False.elim (hrn (Finset.mem_image.mpr ⟨x,hx,he⟩))
      · exact hi1 hx hy he
    · intro x hx y hy he
      rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · rfl
      · exact False.elim (hon (Finset.mem_image.mpr ⟨y,hy,he.symm⟩))
      · exact False.elim (hon (Finset.mem_image.mpr ⟨x,hx,he⟩))
      · exact hi2 hx hy he
    · intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
      · exact False.elim (hne rfl)
      · refine ⟨fun he=>hc (Finset.mem_image.mpr ⟨y,hy,he.symm⟩),?_⟩
        intro he
        exact hd (Finset.mem_image.mpr ⟨y,hy,by simp [he]⟩)
      · refine ⟨fun he=>hc (Finset.mem_image.mpr ⟨x,hx,he⟩),?_⟩
        intro he
        exact hd (Finset.mem_image.mpr ⟨x,hx,he⟩)
      · exact hdiff x hx y hy hne
#print axioms remote_distinct_matching
