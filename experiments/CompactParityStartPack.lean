import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A dense set of good starts has a well-spaced subcollection.
Apply pigeonhole to residues modulo the required spacing, rather
than requiring a short-interval prime estimate at prescribed starts. -/
theorem spaced_start_pack (G : Finset ℕ) (h : ℕ) (hh : 0 < h) :
    ∃ P ⊆ G, G.card ≤ h*P.card ∧
      ∀ i ∈ P, ∀ j ∈ P, i < j → i+h ≤ j := by
  classical
  let f : ℕ → ℕ := fun n => n % h
  have hmap : ∀ n ∈ G, f n ∈ Finset.range h := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.mod_lt n hh)
  let C := fun r => G.filter (fun n => f n = r)
  have hs : G.card = ∑ r ∈ Finset.range h, (C r).card :=
    Finset.card_eq_sum_card_fiberwise (f:=f) (s:=G) (t:=Finset.range h) hmap
  have hex : ∃ r ∈ Finset.range h, G.card ≤ h*(C r).card := by
    by_contra! hn
    have hlt : (∑ r ∈ Finset.range h, h*(C r).card) <
        ∑ r ∈ Finset.range h, G.card :=
      Finset.sum_lt_sum_of_nonempty (⟨0,Finset.mem_range.mpr hh⟩) hn
    rw [←Finset.mul_sum,←hs] at hlt
    simp at hlt
  obtain ⟨r,hr,hc⟩ := hex
  refine ⟨C r,Finset.filter_subset _ _,hc,?_⟩
  intro i hi j hj hij
  have he : i % h = j % h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hi' := Nat.mod_add_div i h
  have hj' := Nat.mod_add_div j h
  have hd : i/h < j/h := by
    by_contra hn
    have hm := Nat.mul_le_mul_left h (le_of_not_gt hn)
    omega
  have hm := Nat.mul_le_mul_left h (show i/h+1 ≤ j/h by omega)
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

#print axioms spaced_start_pack
end Erdos287.CompactPole
