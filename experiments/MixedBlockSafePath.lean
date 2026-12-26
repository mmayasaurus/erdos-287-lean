import MixedBlockArithmetic
open scoped BigOperators
namespace Erdos287

/-- The union of any chain of implication-closed prefixes remains
    gap safe and arithmetic-passing. A reverse-topological ordering
    of contracted SCCs supplies such prefixes. -/
theorem mixed_prefix_path_pass {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (A B : Finset ℕ) (a b : ℕ) (label : ℕ→I) (blocks : List (Finset I))
    (w:ℕ→G) (t:G)
    (hA:gapSafe A a b) (hB:gapSafe B a b)
    (hAI:A⊆Finset.Icc a b) (hBI:B⊆Finset.Icc a b)
    (hbase:∑ n∈A,w n=t)
    (hz:∀ i∈(blocks.map Finset.toList).flatten.toFinset,signedDelta A B w (mixedBlockSites A B label {i})=0)
    (hclosed:∀ k,EdgeClosed (blockEdge A B label) ((blocks.take k).foldr (·∪·) ∅)) :
    ∀ k, let C := ((blocks.take k).foldr (·∪·) ∅)
      gapSafe (mixedMask A B (mixedBlockSites A B label C)) a b ∧
      (∑ n∈mixedMask A B (mixedBlockSites A B label C),w n)=t := by
  classical
  intro k
  dsimp only
  apply mixed_closed_blocks_pass A B a b label _ w t hA hB hAI hBI hbase _ (hclosed k)
  intro i hi
  apply hz
  have hh : ∀ (L:List (Finset I)),i∈L.foldr (·∪·) ∅→∃ S∈L,i∈S := by
    intro L
    induction L with
    | nil=>simp
    | cons S L ih=>
      simp only [List.foldr_cons,Finset.mem_union,List.mem_cons]
      intro h
      rcases h with h|h
      · exact ⟨S,Or.inl rfl,h⟩
      · obtain ⟨T,hT,hiT⟩ := ih h
        exact ⟨T,Or.inr hT,hiT⟩
  obtain ⟨S,hS,hiS⟩ := hh _ hi
  apply List.mem_toFinset.mpr
  apply List.mem_flatten.mpr
  exact ⟨S.toList,List.mem_map.mpr ⟨S,List.mem_of_mem_take hS,rfl⟩,by simpa using hiS⟩

#print axioms mixed_prefix_path_pass
end Erdos287
