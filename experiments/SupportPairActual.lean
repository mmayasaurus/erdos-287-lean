import SupportPairCount
import IntervalFamilyBridge
open scoped BigOperators
namespace Erdos287

/-- Ordered adjacent pairs for a list. -/
def neighborPairs : List ℕ→List (ℕ×ℕ)
  | [] | [_] => []
  | a::b::xs=>(a,b)::neighborPairs (b::xs)

theorem neighbor_pairs_mem (xs : List ℕ) (p : ℕ×ℕ)
    (h:p∈neighborPairs xs) :
    p.1∈xs ∧ p.2∈xs := by
  induction xs with
  | nil => simp [neighborPairs] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [neighborPairs] at h
    | cons b ys =>
      simp only [neighborPairs,List.mem_cons] at h
      rcases h with h|h
      · subst p
        simp
      · obtain ⟨h1,h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1,List.mem_cons_of_mem _ h2⟩

theorem neighbor_pairs_range (xs : List ℕ) (hg:smallGaps xs) (p : ℕ×ℕ)
    (hp:p∈neighborPairs xs) : p.1<p.2 ∧ p.2≤p.1+2 := by
  induction xs with
  | nil=>simp [neighborPairs] at hp
  | cons a xs ih=>
    cases xs with
    | nil=>simp [neighborPairs] at hp
    | cons b ys=>
      simp only [neighborPairs,List.mem_cons] at hp
      rcases hp with h|h
      · subst p
        exact ⟨hg.1,hg.2.1⟩
      · exact ih hg.2.2 h

theorem neighbor_pairs_nodup (xs : List ℕ) (hg:smallGaps xs) :
    (neighborPairs xs).Nodup := by
  induction xs with
  | nil=>simp [neighborPairs]
  | cons a xs ih=>
    cases xs with
    | nil=>simp [neighborPairs]
    | cons b ys=>
      change ((a,b)::neighborPairs (b::ys)).Nodup
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hg.2.2⟩
      intro h
      have hh := (neighbor_pairs_mem (b::ys) (a,b) h).1
      have hs := smallGaps_nodup (a::b::ys) hg
      exact (List.nodup_cons.mp hs).1 hh

theorem adjacent_good_count_pairs (xs : List ℕ) (P : ℕ→Bool) :
    adjacentGoodCount (xs.map P) =
      ((neighborPairs xs).filter (fun x=>P x.1&&P x.2)).length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    cases xs with
    | nil=>rfl
    | cons b ys=>
      simp only [List.map_cons,adjacentGoodCount,neighborPairs,List.filter_cons]
      split <;> simp_all [Nat.add_comm]

/-- If an external theorem bounds the number of possible supported
    neighbor pairs, the arithmetic support-count obstruction follows. -/
theorem actual_support_pair_budget (xs : List ℕ) (P : ℕ→Bool)
    (Q : Finset (ℕ×ℕ)) (hg:smallGaps xs)
    (hQ:∀ p∈neighborPairs xs,P p.1=true→P p.2=true→p∈Q) :
    2*trueCount (xs.map P)≤xs.length+Q.card+1 := by
  classical
  let L := (neighborPairs xs).filter (fun p=>P p.1&&P p.2)
  have hL : L.Nodup := (neighbor_pairs_nodup xs hg).filter _
  have hsub : L.toFinset⊆Q := by
    intro p hp
    have hm := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have he : P p.1=true ∧ P p.2=true := by simpa using hm.2
    obtain ⟨h1,h2⟩ := he
    exact hQ p hm.1 h1 h2
  have hh:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hL] at hh
  apply support_rank_adjacent_budget xs P Q.card
  rw [adjacent_good_count_pairs]
  exact hh

#print axioms neighbor_pairs_range
#print axioms neighbor_pairs_nodup
#print axioms actual_support_pair_budget
end Erdos287
