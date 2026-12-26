import FrozenProductSupport
open scoped BigOperators
/-- Rosa-inspired finite high-congruence reduction. Restore all
unmarked denominators; only the active support of the joint modulus
has to be considered. This is exact, without analytic lifting. -/
def highSupport (I : Finset ℕ) (D m : ℕ) : Finset ℕ :=
  I.filter (fun n=>¬m∣D/n)

def highRestore (I X : Finset ℕ) (D m : ℕ) : Finset ℕ :=
  (I\highSupport I D m)∪X

/-- The high test is equivalent to choosing only active sites and
restoring every inactive site. -/
theorem high_congruence_mask_iff (I : Finset ℕ) (a b D m K : ℕ) :
    (∃ S⊆I,gapSafe S a b ∧ (∑ n∈S,D/n)%m=K%m) ↔
    (∃ X⊆highSupport I D m,gapSafe (highRestore I X D m) a b ∧
      (∑ n∈X,D/n)%m=K%m) := by
  classical
  let H := highSupport I D m
  have hHI : H⊆I := Finset.filter_subset _ _
  have hsupp : ∀ n∈I,¬m∣D/n→n∈H := fun n hn hd=>Finset.mem_filter.mpr ⟨hn,hd⟩
  have hzero : ∀ n∈I\H,((D/n:ℕ):ZMod m)=0 := by
    intro n hn
    apply (ZMod.natCast_eq_zero_iff _ _).2
    by_contra hd
    exact (Finset.mem_sdiff.mp hn).2 (hsupp n (Finset.mem_sdiff.mp hn).1 hd)
  have hrestore (X : Finset ℕ) (hX : X⊆H) :
      (∑ n∈highRestore I X D m,D/n)%m=(∑ n∈X,D/n)%m := by
    have hdis : Disjoint (I\H) X := Finset.disjoint_left.mpr (fun n hn hx=>(Finset.mem_sdiff.mp hn).2 (hX hx))
    have he : (∑ n∈I\H,((D/n:ℕ):ZMod m))=0 := Finset.sum_eq_zero hzero
    have hh : (∑ n∈highRestore I X D m,((D/n:ℕ):ZMod m))=(∑ n∈X,((D/n:ℕ):ZMod m)) := by
      change (∑ n∈(I\H)∪X,((D/n:ℕ):ZMod m))=_
      rw [Finset.sum_union hdis,he,zero_add]
    rw [←Nat.cast_sum,←Nat.cast_sum] at hh
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
  constructor
  · rintro ⟨S,hSI,hg,hk⟩
    let X := S∩H
    have hX : X⊆H := Finset.inter_subset_right
    have hXS : X⊆S := Finset.inter_subset_left
    have hSS : S⊆highRestore I X D m := by
      intro n hn
      by_cases hh:n∈H
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hn,hh⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hSI hn,hh⟩)
    have he : S∩H=X∩H := by simp [X,Finset.inter_assoc]
    have he' := frozen_product_preserves I S X D m hSI (hXS.trans hSI) he
    refine ⟨X,hX,⟨hSS hg.1,hSS hg.2.1,fun i hi hb=>(hg.2.2 i hi hb).imp (fun h=>hSS h) (fun h=>hSS h)⟩,?_⟩
    exact he'.symm.trans hk
  · rintro ⟨X,hX,hg,hk⟩
    refine ⟨highRestore I X D m,Finset.union_subset Finset.sdiff_subset (hX.trans hHI),hg,?_⟩
    exact (hrestore X hX).trans hk
#print axioms high_congruence_mask_iff

/-- With the whole interval available, the only geometric constraints
on active sites are endpoint requirements and adjacent active pairs. -/
theorem high_restore_geometry (a b D m : ℕ) (hab : a≤b) (X : Finset ℕ)
    (hX : X⊆highSupport (Finset.Icc a b) D m) :
    gapSafe (highRestore (Finset.Icc a b) X D m) a b ↔
      (a∈highSupport (Finset.Icc a b) D m→a∈X) ∧
      (b∈highSupport (Finset.Icc a b) D m→b∈X) ∧
      (∀ i, a ≤ i → i < b  → i ∈ highSupport (Finset.Icc a b) D m → i+1 ∈ highSupport (Finset.Icc a b) D m → i ∈ X ∨ i+1∈X) := by
  classical
  let I := Finset.Icc a b
  let H := highSupport I D m
  have hmem (n : ℕ) (hn : n∈H) : n∈highRestore I X D m ↔ n∈X := by simp [highRestore,H] at *; tauto
  constructor
  · intro hg
    exact ⟨fun h=>(hmem a h).mp hg.1,fun h=>(hmem b h).mp hg.2.1,
      fun i hi hj h1 h2=>(hg.2.2 i hi hj).imp (hmem i h1).mp (hmem (i+1) h2).mp⟩
  · rintro ⟨ha,hb,hp⟩
    refine ⟨?_,?_,?_⟩
    · by_cases h:a∈H
      · exact (hmem a h).mpr (ha h)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,h⟩)
    · by_cases h:b∈H
      · exact (hmem b h).mpr (hb h)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,h⟩)
    · intro i hi hj
      by_cases h1:i∈H
      · by_cases h2:i+1∈H
        · exact (hp i hi hj h1 h2).imp (hmem i h1).mpr (hmem (i+1) h2).mpr
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hj.le⟩,h1⟩))
#print axioms high_restore_geometry
