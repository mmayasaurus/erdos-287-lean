import Mathlib.Tactic
open scoped BigOperators
def gapSafe (S : Finset ℕ) (a b : ℕ) : Prop :=
  a∈S ∧ b∈S ∧ ∀ i, a ≤ i → i < b → i∈S ∨ i+1∈S
def moveMask (S : Finset ℕ) (R A : Finset ℕ) : Finset ℕ := (S\R)∪A
/-- Each removed point is interior, removal points are not adjacent,
and every original hole adjacent to a removal is repaired. -/
theorem remote_gap_safe (S R A : Finset ℕ) (a b : ℕ)
    (hg : gapSafe S a b)
    (hR : ∀ i∈R,a < i ∧ i < b ∧ i∈S)
    (hA : Disjoint A S)
    (hn : ∀ i,i∈R → i+1∉R)
    (hrepair : ∀ i∈R,(i-1∉S → i-1∈A) ∧ (i+1∉S → i+1∈A)) :
    gapSafe (moveMask S R A) a b := by
  refine ⟨?_,?_,?_⟩
  · apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨hg.1,fun h=>by have hh:=hR a h;omega⟩
  · apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨hg.2.1,fun h=>by have hh:=hR b h;omega⟩
  · intro i hai hib
    by_cases h1 : i∈R
    · by_cases his : i+1∈S
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨his,hn i h1⟩))
      · exact Or.inr (Finset.mem_union_right _ ((hrepair i h1).2 his))
    · by_cases his : i∈S
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨his,h1⟩))
      · have hip : i+1∈S := (hg.2.2 i hai hib).resolve_left his
        by_cases hr : i+1∈R
        · exact Or.inl (Finset.mem_union_right _ (by simpa using (hrepair (i+1) hr).1 (by simpa using his)))
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hip,hr⟩))
#print axioms remote_gap_safe

/-- Arbitrary choices of distinct remote swaps preserve geometry and size. -/
theorem remote_cube_safe {I : Type*} [DecidableEq I] (S : Finset ℕ) (a b : ℕ)
    (r q : I→ℕ) (T : Finset I)
    (hg : gapSafe S a b)
    (hr : ∀ i∈T,a < r i ∧ r i < b ∧ r i∈S)
    (hq : ∀ i∈T,q i∉S)
    (hri : Set.InjOn r (↑T:Set I)) (hqi : Set.InjOn q (↑T:Set I))
    (hn : ∀ i∈T,∀ j∈T,r i+1≠r j)
    (hrepair : ∀ i∈T,(r i-1∉S → q i=r i-1) ∧ (r i+1∉S → q i=r i+1)) :
    ∀ U⊆T,gapSafe (moveMask S (U.image r) (U.image q)) a b ∧
      (moveMask S (U.image r) (U.image q)).card=S.card := by
  intro U hU
  have hR : ∀ i∈U.image r,a < i ∧ i < b ∧ i∈S := by
    rintro i hi
    obtain ⟨j,hjU,rfl⟩ := Finset.mem_image.mp hi
    exact hr j (hU hjU)
  have hA : Disjoint (U.image q) S := Finset.disjoint_left.mpr (fun i hi hs=>by
    obtain ⟨j,hjU,rfl⟩ := Finset.mem_image.mp hi
    exact hq j (hU hjU) hs)
  have hN : ∀ i,i∈U.image r → i+1∉U.image r := by
    intro i hi hj
    obtain ⟨j,hjU,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hj
    exact hn j (hU hjU) k (hU hk) he.symm
  have hRep : ∀ i∈U.image r,(i-1∉S → i-1∈U.image q) ∧ (i+1∉S → i+1∈U.image q) := by
    intro i hi
    obtain ⟨j,hjU,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨fun h=>Finset.mem_image.mpr ⟨j,hjU,(hrepair j (hU hjU)).1 h⟩,
      fun h=>Finset.mem_image.mpr ⟨j,hjU,(hrepair j (hU hjU)).2 h⟩⟩
  refine ⟨remote_gap_safe S _ _ a b hg hR hA hN hRep,?_⟩
  have hd : Disjoint (S\U.image r) (U.image q) := hA.symm.mono_left Finset.sdiff_subset
  have hsub : U.image r⊆S := fun i hi=>(hR i hi).2.2
  have hrc : (U.image r).card=U.card := Finset.card_image_of_injOn (fun i hi j hj he=>hri (hU hi) (hU hj) he)
  have hqc : (U.image q).card=U.card := Finset.card_image_of_injOn (fun i hi j hj he=>hqi (hU hi) (hU hj) he)
  unfold moveMask
  rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hsub,hrc,hqc]
  have hh := Finset.card_le_card hsub
  rw [hrc] at hh
  omega
#print axioms remote_cube_safe

/-- Distinct move subsets give distinct selected sets. -/
theorem remote_cube_injective {I : Type*} [DecidableEq I] (S : Finset ℕ)
    (r q : I→ℕ) (T : Finset I)
    (hr : ∀ i∈T,r i∈S) (hq : ∀ i∈T,q i∉S)
    (hri : Set.InjOn r (↑T : Set I)) :
    Set.InjOn (fun U : Finset I => moveMask S (U.image r) (U.image q))
      {U | U⊆T} := by
  intro U hU V hV he
  ext i
  have hmem (W : Finset I) (hW : W⊆T) (hi : i∈T) :
      r i∈moveMask S (W.image r) (W.image q) ↔ i∉W := by
    have hnot : r i∉W.image q := by
      intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact hq j (hW hj) (he.symm ▸ hr i hi)
    have hrm : r i∈W.image r ↔ i∈W := by
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
        exact (hri (hW hj) hi he) ▸ hj
      · intro h; exact Finset.mem_image.mpr ⟨i,h,rfl⟩
    simp [moveMask,hnot,hr i hi,hrm]
  by_cases hi : i∈T
  · have hh := hmem U hU hi
    change moveMask S (U.image r) (U.image q)=moveMask S (V.image r) (V.image q) at he
    rw [he,hmem V hV hi] at hh
    tauto
  · exact iff_of_false (fun h=>hi (hU h)) (fun h=>hi (hV h))
#print axioms remote_cube_injective
