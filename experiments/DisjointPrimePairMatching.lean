module
public import ExceptionalPairLoss
@[expose] public section
namespace Erdos287
open Finset
/-- If prime labels of distinct pair candidates never overlap,
a single bad prime can kill at most one pair. This is stronger
than the general uniform 2B bound. -/
theorem matching_survives_bad_labels (C E : Finset ℕ) (f g : ℕ→ℕ)
    (hf : Set.InjOn f (↑C:Set ℕ)) (hg : Set.InjOn g (↑C:Set ℕ))
    (hcross : ∀ n∈C,∀ m∈C, f n≠g m)
    (hC : E.card<C.card) :
    ∃ n∈C,f n∉E ∧ g n∉E := by
  classical
  by_contra hn
  let k : ℕ→ℕ := fun n=>if f n∈E then f n else g n
  have hk : ∀ n∈C,k n∈E := by
    intro n hm
    by_cases hh : f n∈E
    · simp [k,hh]
    · have hh2 : g n∈E := by by_contra h; exact hn ⟨n,hm,hh,h⟩
      simp [k,hh,hh2]
  have hi : Set.InjOn k (↑C:Set ℕ) := by
    intro a ha b hb e
    by_cases hfa : f a∈E <;> by_cases hfb : f b∈E
    · exact hf ha hb (by simpa [k,hfa,hfb] using e)
    · exact False.elim (hcross a ha b hb (by simpa [k,hfa,hfb] using e))
    · exact False.elim (hcross b hb a ha (by simpa [k,hfa,hfb] using e.symm))
    · exact hg ha hb (by simpa [k,hfa,hfb] using e)
  have hsub : C.image k⊆E := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    exact hk n hn
  have hh := card_le_card hsub
  rw [card_image_of_injOn hi] at hh
  omega

#print axioms matching_survives_bad_labels
end Erdos287
