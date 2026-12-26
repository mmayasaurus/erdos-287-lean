import GreedyPrefixDominance
import FrozenEnvelopeMass
open scoped BigOperators
namespace GreedyPrefixPack

/-- The three-site neighborhood of a forced hole. -/
def near (n : ℕ) : Finset ℕ := {n-1,n,n+1}
def blocked (F : Finset ℕ) : Finset ℕ := F.biUnion near

theorem independent_three_bound (G : Finset ℕ) (n : ℕ)
    (hG : ∀ j∈G,j+1∉G) : (G∩near n).card≤2 := by
  classical
  by_cases hn:n=0
  · subst n
    have hh : near 0=({0,1}:Finset ℕ) := by decide
    rw [hh]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  · by_cases hm:n∈G
    · have h1 : n+1∉G := hG n hm
      have h2 : n-1∉G := by intro h; exact hG (n-1) h (by simpa [show n-1+1=n by omega] using hm)
      have hsub : G∩near n⊆{n} := by
        intro j hj
        obtain ⟨hjG,hjn⟩ := Finset.mem_inter.mp hj
        simp [near] at hjn
        rcases hjn with h|h|h
        · exact False.elim (h2 (h ▸ hjG))
        · simp [h]
        · exact False.elim (h1 (h ▸ hjG))
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : G∩near n⊆{n-1,n+1} := by
        intro j hj
        obtain ⟨hjG,hjn⟩ := Finset.mem_inter.mp hj
        simp [near] at hjn
        rcases hjn with h|h|h
        · simp [h]
        · exact False.elim (hm (h ▸ hjG))
        · simp [h]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
#print axioms independent_three_bound

theorem blocked_prefix_budget (G F : Finset ℕ) (t : ℕ)
    (hG : ∀ n∈G,n+1∉G) :
    ((preSites G t)∩blocked F).card≤2*(preSites F t).card+(if t+1∈F then 1 else 0) := by
  classical
  let P := preSites G t
  let Q := preSites F t
  let E := F.filter (fun n=>n=t+1)
  have hsub : P∩blocked F⊆(Q.biUnion (fun j=>P∩near j))∪(E.biUnion (fun j=>P∩near j)) := by
    intro n hn
    obtain ⟨hnP,hnB⟩ := Finset.mem_inter.mp hn
    obtain ⟨j,hjF,hnj⟩ := Finset.mem_biUnion.mp hnB
    have hnle := (Finset.mem_filter.mp hnP).2
    have hnj' : n=j-1 ∨ n=j ∨ n=j+1 := by simpa [near] using hnj
    by_cases hj:j≤t
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hjF,hj⟩,Finset.mem_inter.mpr ⟨hnP,hnj⟩⟩)
    · have he : j=t+1 := by rcases hnj' with h|h|h <;> omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hjF,he⟩,Finset.mem_inter.mpr ⟨hnP,hnj⟩⟩)
  have hP : ∀ n∈P,n+1∉P := fun n hn hh=>hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hh).1
  have h1 : (Q.biUnion (fun j=>P∩near j)).card≤2*Q.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ j∈Q,2 := Finset.sum_le_sum (fun j _=>independent_three_bound P j hP)
      _ = _ := by simp [Nat.mul_comm]
  have h2 : (E.biUnion (fun j=>P∩near j)).card ≤ (if t+1∈F then 1 else 0) := by
    by_cases h:t+1∈F
    · rw [if_pos h]
      have hh : E={t+1} := by ext j; simp [E]; intro he; exact he ▸ h
      rw [hh]; simp only [Finset.singleton_biUnion]
      have hs : P∩near (t+1)⊆{t} := by
        intro n hn
        obtain ⟨hnP,hnj⟩ := Finset.mem_inter.mp hn
        have hnle := (Finset.mem_filter.mp hnP).2
        simp [near] at hnj
        simp
        omega
      exact (Finset.card_le_card hs).trans (by simp)
    · rw [if_neg h]
      have hh : E=∅ := by ext j; simp [E]; intro hh he; exact h (he ▸ hh)
      simp [hh]
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (Q.biUnion (fun j=>P∩near j)) (E.biUnion (fun j=>P∩near j))
  change (P∩blocked F).card≤2*Q.card+(if t+1∈F then 1 else 0)
  omega
#print axioms blocked_prefix_budget
end GreedyPrefixPack
