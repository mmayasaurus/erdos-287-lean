import GapNominations
open scoped BigOperators
def safeInterior (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (nominees S a b).filter fun i=>i+1∈S
/-- Every nominated site failing the two-neighbor rule maps injectively
to a hole immediately on its right. -/
theorem safe_density_count (S : Finset ℕ) (a b : ℕ) :
    (oneGaps S a b).card≤(safeInterior S a b).card+(holes S a b).card+1 := by
  classical
  let N := nominees S a b
  let T := safeInterior S a b
  let U := N\T
  have hT : T⊆N := Finset.filter_subset _ _
  have hUC : U.card=N.card-T.card := Finset.card_sdiff_of_subset hT
  have hmap : U.image (fun i=>i+1)⊆holes S a b := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiN,hiT⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hne,hiG⟩ := Finset.mem_erase.mp hiN
    obtain ⟨hiI,hiS⟩ := Finset.mem_filter.mp hiG
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hiI
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro h
    exact hiT (Finset.mem_filter.mpr ⟨hiN,h⟩)
  have hUc : U.card≤(holes S a b).card := by
    have hh := Finset.card_le_card hmap
    rw [Finset.card_image_of_injective _ (fun i j h=>by omega)] at hh
    exact hh
  have hN : (oneGaps S a b).card≤N.card+1 := by
    dsimp [N,nominees]
    by_cases h : b∈oneGaps S a b
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hcard := Finset.card_le_card hT
  change (oneGaps S a b).card ≤ T.card+(holes S a b).card+1
  omega
#print axioms safe_density_count
/-- Numeric form: if u=2m-N-1 and h=N-m, then the two-neighbor count
is at least 3m-2N-2. This lemma exposes the count identities as hypotheses. -/
theorem safe_density_numeric (u h s m N : ℕ)
    (hu : u+N+1=2*m) (hh : h+m=N) (hs : u≤s+h+1) :
    3*m≤s+2*N+2 := by omega
#print axioms safe_density_numeric

/-- No-adjacent-hole condition means each nonterminal omitted site
has a retained successor. Counting edges from their right endpoints
gives the exact unit-gap and hole count identity. -/
theorem gap_count_identity (S : Finset ℕ) (a b : ℕ)
    (hab : a≤b) (hS : S⊆Finset.Icc a b) (hg : gapSafe S a b) :
    (oneGaps S a b).card + (holes S a b).card + 1 = S.card := by
  classical
  let H := holes S a b
  let U := oneGaps S a b
  have hHa : H.image (fun i=>i+1)⊆S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiI,hiS⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hiI
    have hlt : i<b := by
      by_contra h
      have he : i=b := by omega
      subst i; exact hiS hg.2.1
    exact (hg.2.2 i ha hlt).resolve_left hiS
  have hU : U⊆S := fun i hi=>(Finset.mem_filter.mp hi).2.1
  have hdis : Disjoint U (H.image (fun i=>i+1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hj
    have hh := (Finset.mem_filter.mp hi).2.2
    have he' : i-1=z := by omega
    exact (Finset.mem_sdiff.mp hz).2 (he' ▸ hh)
  have hA : a∉U∪H.image (fun i=>i+1) := by
    intro he
    rcases Finset.mem_union.mp he with hu|hh
    · have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      omega
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have hai := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1
      omega
  have hcover : insert a (U∪H.image (fun i=>i+1))=S := by
    ext i
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hg.1
      · rcases Finset.mem_union.mp h with h|h
        · exact hU h
        · exact hHa h
    · intro hi
      by_cases he : i=a
      · exact Finset.mem_insert.mpr (Or.inl he)
      have hiI := Finset.mem_Icc.mp (hS hi)
      have hit : a+1 ≤ i := by omega
      apply Finset.mem_insert.mpr
      right
      by_cases hL : i-1∈S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hit,hiI.2⟩,hi,hL⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨i-1,Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hL⟩,by omega⟩
  have hh := congrArg Finset.card hcover
  rw [Finset.card_insert_of_notMem hA,Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ (fun i j h=>by omega)] at hh
  exact hh
#print axioms gap_count_identity
theorem safe_density_actual (S : Finset ℕ) (a b : ℕ)
    (hab : a≤b) (hS : S⊆Finset.Icc a b) (hg : gapSafe S a b) :
    3*S.card≤(safeInterior S a b).card+2*(b-a+1)+2 := by
  have hu := gap_count_identity S a b hab hS hg
  have hh := Finset.card_sdiff_of_subset hS
  rw [Nat.card_Icc] at hh
  have hc := Finset.card_le_card hS
  rw [Nat.card_Icc] at hc
  have hs := safe_density_count S a b
  unfold holes at hu hs
  rw [hh] at hu hs
  omega
#print axioms safe_density_actual
