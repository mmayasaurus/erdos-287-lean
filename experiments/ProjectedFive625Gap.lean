import ProjectedFive625List
open Erdos287
namespace ProjectedFive625
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fixed_adjacent_coverage : ((List.range' 219 406).all
    (fun n=>decide (n∈fixed ∨ n+1∈fixed)))=true := by decide +kernel
theorem fixed_selected (x : Fin 10→Bool) (n : ℕ) (h : n∈fixed) : n∈ordered x := by
  unfold fixed at h
  obtain ⟨hr,hn⟩ := List.mem_filter.mp h
  change decide (n∉[221,238,248,253,279,286,289,299,304,322,338,341,361,437,475,481,493,507,527,529,552,578,589])=true at hn
  have hh := of_decide_eq_true hn
  apply List.mem_filter.mpr
  refine ⟨hr,decide_eq_true ?_⟩
  constructor
  · intro ho
    apply hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho ⊢
    tauto
  · intro i hi
    fin_cases i <;> simp [site] at hi <;> subst n <;> simp at hh
theorem ordered_coverage (x : Fin 10→Bool) (n : ℕ) (hl : 219≤n) (hr : n<625) :
    n∈ordered x ∨ n+1∈ordered x := by
  have hm : n∈List.range' 219 406 := List.mem_range'_1.mpr (by omega)
  have h := of_decide_eq_true (List.all_eq_true.mp fixed_adjacent_coverage n hm)
  exact h.imp (fixed_selected x n) (fixed_selected x (n+1))
#print axioms ordered_coverage
/-- Strictly increasing list with no omitted adjacent pair in the
span of its endpoints has gaps at most two. -/
theorem gaps_from_coverage (L : List ℕ)
    (ho : L.Pairwise (· < ·))
    (hc : ∀ n, (∃ a∈L,a≤n) → (∃ b∈L,n+1≤b) → n∈L ∨ n+1∈L) :
    smallGaps L := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    cases L with
    | nil => trivial
    | cons b bs =>
      have hab := (List.pairwise_cons.mp ho).1 b (by simp)
      have hg : b≤a+2 := by
        by_contra! h
        have hh := hc (a+1) ⟨a,by simp,by omega⟩ ⟨b,by simp,by omega⟩
        rcases hh with hh|hh <;> simp only [List.mem_cons] at hh
        · rcases hh with he|he|he
          · omega
          · omega
          · have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 _ he
            omega
        · rcases hh with he|he|he
          · omega
          · omega
          · have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 _ he
            omega
      refine ⟨hab,hg,ih (List.pairwise_cons.mp ho).2 ?_⟩
      intro n hl hr
      have hh := hc n (by obtain ⟨d,hd,he⟩ := hl; exact ⟨d,List.mem_cons_of_mem _ hd,he⟩)
        (by obtain ⟨d,hd,he⟩ := hr; exact ⟨d,List.mem_cons_of_mem _ hd,he⟩)
      obtain ⟨d,hd,he⟩ := hl
      have had := (List.pairwise_cons.mp ho).1 d hd
      rcases hh with hh|hh
      · rcases List.mem_cons.mp hh with h|h
        · omega
        · exact Or.inl h
      · rcases List.mem_cons.mp hh with h|h
        · omega
        · exact Or.inr h
theorem all_gap_valid (x : Fin 10→Bool) : smallGaps (ordered x) := by
  apply gaps_from_coverage
  · unfold ordered
    exact (List.pairwise_lt_range' _ (by decide)).filter _
  · intro n hl hr
    obtain ⟨a,ha,ha'⟩ := hl
    obtain ⟨b,hb,hb'⟩ := hr
    have ha0 := List.mem_range'_1.mp (List.mem_filter.mp ha).1
    have hb0 := List.mem_range'_1.mp (List.mem_filter.mp hb).1
    exact ordered_coverage x n (by omega) (by omega)
#print axioms all_gap_valid
end ProjectedFive625
namespace ProjectedFive625
theorem ordered_mem (x : Fin 10→Bool) (n : ℕ) : n∈ordered x ↔ n∈unsorted x := by
  constructor
  · intro hn
    obtain ⟨hr,he⟩ := List.mem_filter.mp hn
    have hh := of_decide_eq_true he
    by_cases h : ∃ i : Fin 10,n=site i
    · obtain ⟨i,hi⟩ := h
      exact List.mem_append.mpr (Or.inr ((optional_mem x n).mpr ⟨i,hi,hh.2 i hi⟩))
    · apply List.mem_append.mpr
      left
      apply List.mem_filter.mpr
      refine ⟨hr,decide_eq_true ?_⟩
      intro hm
      have hh' : n∉[238,248,253,286,289,304,322,338,341,361,507,529,578] := hh.1
      have hsite : n∉[221,299,437,589,527,493,481,552,475,279] := by
        intro hm'
        apply h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
        rcases hm' with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'
        all_goals subst n
        exact ⟨0,rfl⟩
        exact ⟨1,rfl⟩
        exact ⟨2,rfl⟩
        exact ⟨3,rfl⟩
        exact ⟨4,rfl⟩
        exact ⟨5,rfl⟩
        exact ⟨6,rfl⟩
        exact ⟨7,rfl⟩
        exact ⟨8,rfl⟩
        exact ⟨9,rfl⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm hh' hsite
      tauto
  · intro hn
    rcases List.mem_append.mp hn with hf|ho
    · exact fixed_selected x n hf
    · obtain ⟨i,hi,hx⟩ := (optional_mem x n).mp ho
      subst n
      apply List.mem_filter.mpr
      refine ⟨?_,decide_eq_true ⟨?_,?_⟩⟩
      · fin_cases i <;> decide
      · fin_cases i <;> decide
      · intro j hj
        rwa [← site_injective hj]
#print axioms ordered_mem
end ProjectedFive625
namespace ProjectedFive625
theorem unsorted_nodup (x : Fin 10→Bool) : (unsorted x).Nodup := by
  unfold unsorted
  rw [List.nodup_append]
  refine ⟨(List.nodup_range').filter _,?_,?_⟩
  · -- optional is a sublist of the distinct sites
    have hh : ∀ (L : List (Fin 10)), L.Nodup → ((L.map fun i=>if x i then [site i] else []).flatten).Nodup := by
      intro L hl
      induction L with
      | nil => simp
      | cons i L ih =>
        have hi := (List.nodup_cons.mp hl).1
        have ht := ih (List.nodup_cons.mp hl).2
        by_cases hx : x i=true
        · simp only [List.map_cons,hx,ite_true,List.flatten_cons,List.singleton_append,List.nodup_cons,ht,and_true]
          intro hm
          obtain ⟨l,hl',hm'⟩ := List.mem_flatten.mp hm
          obtain ⟨j,hj,he⟩ := List.mem_map.mp hl'
          subst l
          by_cases hj' : x j=true
          · have he' : site i=site j := by simpa [hj'] using hm'
            exact hi (site_injective he' ▸ hj)
          · simp [hj'] at hm'
        · simpa [hx] using ht
    unfold optional
    have he : (List.finRange 10).map (fun i=>if x i then [site i] else [])=
        List.ofFn (fun i : Fin 10=>if x i then [site i] else []) := by
      unfold List.finRange
      rw [List.map_ofFn]
      rfl
    rw [←he]
    exact hh _ (List.nodup_finRange 10)
  · intro a ha b hb he
    subst b
    obtain ⟨i,hi,hx⟩ := (optional_mem x a).mp hb
    subst a
    have hna := of_decide_eq_true (List.mem_filter.mp ha).2
    fin_cases i <;> simp [fixed,site] at hna
theorem ordered_perm (x : Fin 10→Bool) : (ordered x).Perm (unsorted x) := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range').filter _) (unsorted_nodup x)
  ext n
  simpa only [List.mem_toFinset,ordered] using ordered_mem x n
theorem ordered_exclusion (x : Fin 10→Bool) : ((ordered x).map fun d : ℕ=>(1:ℚ)/d).sum≠1 := by
  rw [((ordered_perm x).map (fun d : ℕ=>(1:ℚ)/d)).sum_eq,actual_mass]
  exact exact_exclusion x
#print axioms ordered_exclusion
end ProjectedFive625
