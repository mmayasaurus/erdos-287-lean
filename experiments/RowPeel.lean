import Mathlib.Tactic
import SmallRowRigidity
open scoped BigOperators
namespace RowPeel

/-- Abstract elimination theorem: an initial family of possible differences
and a sequence of forced variables leave no possible nonzero differences. -/
theorem peel_forces_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (row : ι→Finset ι) (a : ι→ℤ)
    (hbound : ∀ i∈S, -1≤a i ∧ a i≤1)
    (hrow : ∀ i∈S, row i⊆S)
    (hlocal : ∀ i∈S, ((row i).filter (fun j=>a j≠0)).card≤2 →
      ∀ j∈row i,a j=0)
    (hpeel : ∀ T⊆S, T.Nonempty → ∃ i∈S,
        (row i∩T).Nonempty ∧ (row i∩T).card≤2) :
    ∀ i∈S,a i=0 := by
  classical
  let T := S.filter (fun i=>a i≠0)
  by_contra! h
  obtain ⟨i,hi,hne⟩ := h
  have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hne⟩⟩
  obtain ⟨k,hk,hkn,hkc⟩ := hpeel T (Finset.filter_subset _ _) ht
  have he : row k∩T=(row k).filter (fun j=>a j≠0) := by
    ext j
    simp only [Finset.mem_inter,Finset.mem_filter,T]
    constructor
    · intro h; exact ⟨h.1,h.2.2⟩
    · intro h; exact ⟨h.1,hrow k hk h.1,h.2⟩
  have hc : ((row k).filter (fun j=>a j≠0)).card≤2 := by rwa [←he]
  obtain ⟨j,hj⟩ := hkn
  have hj' := Finset.mem_filter.mp (he ▸ hj)
  exact hj'.2 (hlocal k hk hc j hj'.1)

/-- Coupled rows with a 2-degeneracy certificate have no nonzero
compatible signed difference, under the large-prime cofactor hypotheses. -/
theorem arithmetic_peel {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (row : ι→Finset ι) (p : ι→ℤ) (c u : ι→ι→ℤ) (a : ι→ℤ)
    (hbound : ∀ i∈S, -1≤a i ∧ a i≤1)
    (hrow : ∀ i∈S, row i⊆S)
    (hp : ∀ i∈S,0<p i)
    (hc : ∀ i∈S,∀ j∈row i,0<c i j ∧ c i j<p i)
    (hpair : ∀ i∈S,∀ j∈row i,∀ k∈row i,j≠k →
      c i j≠c i k ∧ c i j+c i k<p i)
    (hu : ∀ i∈S,∀ j∈row i,p i∣c i j*u i j-1)
    (hs : ∀ i∈S,p i∣∑ j∈row i,a j*u i j)
    (hpeel : ∀ T⊆S, T.Nonempty → ∃ i∈S,
        (row i∩T).Nonempty ∧ (row i∩T).card≤2) :
    ∀ i∈S,a i=0 := by
  classical
  apply peel_forces_zero S row a hbound hrow _ hpeel
  intro i hi hl j hj
  by_contra hne
  let T := (row i).filter (fun k=>a k≠0)
  have ht : T.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hne⟩⟩
  have hsub : T⊆row i := Finset.filter_subset _ _
  have hsum : (∑ k∈T,a k*u i k) = ∑ k∈row i,a k*u i k := by
    apply Finset.sum_subset hsub
    intro k hk hkt
    have hz : a k=0 := by
      by_contra hn
      exact hkt (Finset.mem_filter.mpr ⟨hk,hn⟩)
    simp [hz]
  have h := SmallRowRigidity.row_difference_support T (p i) (c i) (u i) a (hp i hi) ht
    (fun k hk=>hc i hi k (hsub hk))
    (fun k hk l hl hkl=>hpair i hi k (hsub hk) l (hsub hl) hkl)
    (fun k hk=>hu i hi k (hsub hk))
    (fun k hk=>⟨hbound k (hrow i hi (hsub hk)),(Finset.mem_filter.mp hk).2⟩)
    (by rw [hsum]; exact hs i hi)
  change T.card≤2 at hl
  omega

/-- The arithmetic certificate gives uniqueness of compatible binary
assignments, rather than requiring the zero-difference directly. -/
theorem arithmetic_peel_unique {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (row : ι→Finset ι) (p : ι→ℤ) (c u : ι→ι→ℤ) (x y : ι→ℤ)
    (hx : ∀ i∈S, 0≤x i ∧ x i≤1) (hy : ∀ i∈S,0≤y i ∧ y i≤1)
    (hrow : ∀ i∈S, row i⊆S)
    (hp : ∀ i∈S,0<p i)
    (hc : ∀ i∈S,∀ j∈row i,0<c i j ∧ c i j<p i)
    (hpair : ∀ i∈S,∀ j∈row i,∀ k∈row i,j≠k →
      c i j≠c i k ∧ c i j+c i k<p i)
    (hu : ∀ i∈S,∀ j∈row i,p i∣c i j*u i j-1)
    (hs : ∀ i∈S,p i∣(∑ j∈row i,x j*u i j)-(∑ j∈row i,y j*u i j))
    (hpeel : ∀ T⊆S, T.Nonempty → ∃ i∈S,
        (row i∩T).Nonempty ∧ (row i∩T).card≤2) :
    ∀ i∈S,x i=y i := by
  classical
  have h := arithmetic_peel S row p c u (fun i=>x i-y i)
    (fun i hi=>by have := hx i hi; have := hy i hi; omega) hrow hp hc hpair hu
    (fun i hi=>by
      convert hs i hi using 1
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj; ring) hpeel
  intro i hi
  exact sub_eq_zero.mp (h i hi)

#print axioms arithmetic_peel_unique
#print axioms arithmetic_peel
#print axioms peel_forces_zero
end RowPeel
