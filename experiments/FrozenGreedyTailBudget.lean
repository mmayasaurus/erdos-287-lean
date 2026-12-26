import FrozenGreedySuffix
open scoped BigOperators
namespace GreedyPrefixPack
/-- Suffix loss is symmetric, with a possible forced hole just
before the threshold. The zero boundary is handled separately. -/
theorem blocked_tail_budget (G F : Finset ℕ) (t : ℕ)
    (hG : ∀ n∈G,n+1∉G) :
    ((tailSites G t)∩blocked F).card≤2*(tailSites F t).card+(if 0 < t ∧ t-1∈F then 1 else 0) := by
  classical
  let P := tailSites G t
  let Q := tailSites F t
  let E := F.filter (fun n=>0 < t ∧ n=t-1)
  have hsub : P∩blocked F⊆(Q.biUnion (fun j=>P∩near j))∪(E.biUnion (fun j=>P∩near j)) := by
    intro n hn
    obtain ⟨hnP,hnB⟩ := Finset.mem_inter.mp hn
    obtain ⟨j,hjF,hnj⟩ := Finset.mem_biUnion.mp hnB
    have hnle := (Finset.mem_filter.mp hnP).2
    have hnj' : n=j-1 ∨ n=j ∨ n=j+1 := by simpa [near] using hnj
    by_cases hj:t≤j
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hjF,hj⟩,Finset.mem_inter.mpr ⟨hnP,hnj⟩⟩)
    · have he : j=t-1 := by rcases hnj' with h|h|h <;> omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hjF,by omega,he⟩,Finset.mem_inter.mpr ⟨hnP,hnj⟩⟩)
  have hP : ∀ n∈P,n+1∉P := fun n hn hh=>hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hh).1
  have h1 : (Q.biUnion (fun j=>P∩near j)).card≤2*Q.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ j∈Q,2 := Finset.sum_le_sum (fun j _=>independent_three_bound P j hP)
      _ = _ := by simp [Nat.mul_comm]
  have h2 : (E.biUnion (fun j=>P∩near j)).card ≤ (if 0 < t ∧ t-1∈F then 1 else 0) := by
    by_cases h:0 < t ∧ t-1∈F
    · rw [if_pos h]
      have hh : E={t-1} := by ext j; simp [E,h.1]; intro he; exact he ▸ h.2
      rw [hh]; simp only [Finset.singleton_biUnion]
      have hs : P∩near (t-1)⊆{t} := by
        intro n hn
        obtain ⟨hnP,hnj⟩ := Finset.mem_inter.mp hn
        have hnle := (Finset.mem_filter.mp hnP).2
        simp [near] at hnj
        simp
        omega
      exact (Finset.card_le_card hs).trans (by simp)
    · rw [if_neg h]
      have hh : E=∅ := by ext j; simp [E]; intro hj hpos he; exact h ⟨hpos,he ▸ hj⟩
      simp [hh]
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (Q.biUnion (fun j=>P∩near j)) (E.biUnion (fun j=>P∩near j))
  change (P∩blocked F).card≤2*Q.card+(if 0 < t ∧ t-1∈F then 1 else 0)
  omega
#print axioms blocked_tail_budget
end GreedyPrefixPack
