import HighMaskMaximalActual
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A zero-sum-free set of positive denominator sites gives an injective
    map of its ordered prefix sums, including the empty prefix. -/
theorem zero_free_prefix_injective {G : Type*} [AddCommGroup G]
    (H : Finset ℕ) (w : ℕ → G) (hpos : 0∉H)
    (hzero : ∀ T ⊆ H, T.Nonempty → (∑ n∈T,w n)≠0) :
    Set.InjOn (fun k : ℕ=>∑ n∈H.filter (fun n=>n≤k),w n)
      (↑(insert 0 H) : Set ℕ) := by
  classical
  intro i hi j hj he
  have hlt (a b : ℕ) (hab : a<b) (hb : b∈insert 0 H) :
      (∑ n∈H.filter (fun n=>n≤a),w n) ≠
        (∑ n∈H.filter (fun n=>n≤b),w n) := by
    intro h
    let A := H.filter (fun n=>n≤a)
    let B := H.filter (fun n=>n≤b)
    have hAB : A⊆B := by
      intro n hn
      obtain ⟨hnH,hnA⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnH,hnA.trans hab.le⟩
    have hdiff : (B\A).Nonempty := by
      refine ⟨b,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_insert.mp hb).resolve_left (by omega),le_rfl⟩
      intro hh
      exact hab.not_ge (Finset.mem_filter.mp hh).2
    have hsubset : B\A⊆H := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hsum := Finset.sum_sdiff (f:=w) hAB
    change (∑ n∈B\A,w n) + (∑ n∈A,w n) = (∑ n∈B,w n) at hsum
    change (∑ n∈A,w n)=(∑ n∈B,w n) at h
    rw [←h] at hsum
    exact hzero _ hsubset hdiff (by exact add_right_cancel (hsum.trans (zero_add _).symm))
  rcases lt_trichotomy i j with h|h|h
  · exact (hlt i j h hj he).elim
  · exact h
  · exact (hlt j i h hi he.symm).elim

theorem zero_free_card_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (H : Finset ℕ) (w : ℕ → G) (hpos : 0∉H)
    (hzero : ∀ T ⊆ H, T.Nonempty → (∑ n∈T,w n)≠0) :
    H.card+1 ≤ Fintype.card G := by
  classical
  have hh := Finset.card_le_card_of_injOn
    (fun k : ℕ=>∑ n∈H.filter (fun n=>n≤k),w n)
    (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
    (zero_free_prefix_injective H w hpos hzero)
  simpa [Finset.card_insert_of_notMem hpos] using hh

#print axioms zero_free_prefix_injective
#print axioms zero_free_card_bound
end Erdos287
