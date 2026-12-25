import Mathlib.Tactic
open scoped BigOperators
namespace NonSmoothPacking
open Classical
noncomputable def nonSmooth (Y d:ℕ) : Prop := ∃ p∈Finset.range (d+1),p.Prime ∧ Y<p ∧ p∣d
noncomputable instance (Y : ℕ) : DecidablePred (nonSmooth Y) := Classical.decPred _
/-- Selecting at least one site in each pair of disjoint consecutive
nonsmooth sites forces at least one nonsmooth selected site per pair. -/
theorem nonsmooth_pair_budget {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (n : ι→ℕ) (A : Finset ℕ) (Y : ℕ)
    (hsep : ∀ i∈I,∀ j∈I,i≠j → n i+1<n j ∨ n j+1<n i)
    (hpos : ∀ i∈I,0<n i)
    (hgap : ∀ i∈I,n i∈A∨n i+1∈A)
    (hn : ∀ i∈I,∃ p : ℕ,p.Prime ∧ Y<p ∧ p∣n i)
    (hn' : ∀ i∈I,∃ p : ℕ,p.Prime ∧ Y<p ∧ p∣n i+1) :
    I.card ≤ (A.filter (nonSmooth Y)).card := by
  let f := fun i=>if n i∈A then n i else n i+1
  have hi : Set.InjOn f I := by
    intro i hi j hj he
    by_contra hne
    have hs:=hsep i hi j hj hne
    unfold f at he
    split_ifs at he <;> omega
  have hsub : I.image f ⊆ A.filter (nonSmooth Y) := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    unfold f
    split_ifs with h
    · refine Finset.mem_filter.mpr ⟨h,?_⟩
      unfold nonSmooth
      obtain ⟨p,hp,hY,hpd⟩ := hn i hi
      refine ⟨p,Finset.mem_range.mpr ?_,hp,hY,hpd⟩
      -- Positive d is needed to bound p by d.
      by_cases hz : n i=0
      · have := hpos i hi; omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hpd
        omega
    · refine Finset.mem_filter.mpr ⟨(hgap i hi).resolve_left h,?_⟩
      unfold nonSmooth
      obtain ⟨p,hp,hY,hpd⟩ := hn' i hi
      refine ⟨p,Finset.mem_range.mpr ?_,hp,hY,hpd⟩
      have := Nat.le_of_dvd (by omega : 0<n i+1) hpd
      omega
  rw [←Finset.card_image_of_injOn hi]
  exact Finset.card_le_card hsub
#print axioms nonsmooth_pair_budget
end NonSmoothPacking
