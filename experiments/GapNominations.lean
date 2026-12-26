import IndependentGapGeometry
def holes (S : Finset ℕ) (a b : ℕ) : Finset ℕ := (Finset.Icc a b)\S
def oneGaps (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (a+1) b).filter fun n=> n∈S ∧ n-1∈S
def nominees (S : Finset ℕ) (a b : ℕ) : Finset ℕ := (oneGaps S a b).erase b
/-- Enough nonadjacent nominees exist by the elementary parity partition. -/
theorem choose_gap_nominees (S : Finset ℕ) (a b m : ℕ)
    (hm : 2*m≤(oneGaps S a b).card) :
    ∃ R⊆nominees S a b, R.card=m ∧ ∀ i∈R,∀ j∈R,i+1≠j := by
  let N := nominees S a b
  let E := N.filter fun i=>i%2=0
  let O := N.filter fun i=>i%2=1
  have hN : (oneGaps S a b).card≤N.card+1 := by
    dsimp [N,nominees]
    by_cases h : b∈oneGaps S a b
    · rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hdis : Disjoint E O := by
    apply Finset.disjoint_left.mpr
    intro i he ho
    have hh := (Finset.mem_filter.mp he).2
    have hh' := (Finset.mem_filter.mp ho).2
    omega
  have hEO : E∪O=N := by
    ext i
    simp only [E,O,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h; by_cases he : i%2=0
      · exact Or.inl ⟨h,he⟩
      · exact Or.inr ⟨h,by omega⟩
  have hcard : E.card+O.card=N.card := by rw [←Finset.card_union_of_disjoint hdis,hEO]
  have h : m≤E.card ∨ m≤O.card := by omega
  rcases h with h|h
  · obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq h
    refine ⟨R,hR.trans (Finset.filter_subset _ _),hRc,?_⟩
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp (hR hi)).2
    have hj' := (Finset.mem_filter.mp (hR hj)).2
    omega
  · obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq h
    refine ⟨R,hR.trans (Finset.filter_subset _ _),hRc,?_⟩
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp (hR hi)).2
    have hj' := (Finset.mem_filter.mp (hR hj)).2
    omega
#print axioms choose_gap_nominees

/-- Extend a prescribed injection on demanded holes to an injection on
every nominated removal, if there are sufficiently many holes. -/
theorem extend_hole_pairing (R H : Finset ℕ) (d : ℕ→ℕ) (need : ℕ→Prop)
    [DecidablePred need] (hcard : R.card≤H.card)
    (hd : ∀ i∈R,need i → d i∈H)
    (hi : Set.InjOn d (↑(R.filter need):Set ℕ)) :
    ∃ q : ℕ→ℕ, (∀ i∈R,q i∈H) ∧ Set.InjOn q (↑R:Set ℕ) ∧
      ∀ i∈R,need i → q i=d i := by
  classical
  let B := R.filter need
  let C := R\B
  let K := H\B.image d
  have hB : B⊆R := Finset.filter_subset _ _
  have hBH : B.image d⊆H := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hir,hin⟩ := Finset.mem_filter.mp hi'
    exact hd i hir hin
  have hBc : (B.image d).card=B.card := Finset.card_image_of_injOn hi
  have hCc : C.card=R.card-B.card := Finset.card_sdiff_of_subset hB
  have hKc : K.card=H.card-B.card := by rw [Finset.card_sdiff_of_subset hBH,hBc]
  have hK : Fintype.card (C : Set ℕ)≤Fintype.card (K : Set ℕ) := by
    change Fintype.card ↥C ≤ Fintype.card ↥K
    rw [Fintype.card_coe,Fintype.card_coe,hCc,hKc]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hK
  let q : ℕ→ℕ := fun i=>if h : i∈C then (f ⟨i,h⟩).val else d i
  have hBq (i : ℕ) (h : i∈B) : q i=d i := by
    have hh : i∉C := fun hc=>(Finset.mem_sdiff.mp hc).2 h
    simp [q,hh]
  have hCq (i : ℕ) (h : i∈C) : q i=(f ⟨i,h⟩).val := by simp [q,h]
  have hqB (i : ℕ) (h : i∈B) : q i∈B.image d := by
    rw [hBq i h]; exact Finset.mem_image.mpr ⟨i,h,rfl⟩
  have hqC (i : ℕ) (h : i∈C) : q i∈K := by
    rw [hCq i h]; exact (f ⟨i,h⟩).property
  refine ⟨q,?_,?_,?_⟩
  · intro i hir
    by_cases hib : i∈B
    · exact hBH (hqB i hib)
    · exact (Finset.mem_sdiff.mp (hqC i (Finset.mem_sdiff.mpr ⟨hir,hib⟩))).1
  · intro i hir j hjr he
    by_cases hib : i∈B <;> by_cases hjb : j∈B
    · exact hi hib hjb (by simpa [hBq i hib,hBq j hjb] using he)
    · exact False.elim ((Finset.mem_sdiff.mp (hqC j (Finset.mem_sdiff.mpr ⟨hjr,hjb⟩))).2 (he ▸ hqB i hib))
    · exact False.elim ((Finset.mem_sdiff.mp (hqC i (Finset.mem_sdiff.mpr ⟨hir,hib⟩))).2 (he.symm ▸ hqB j hjb))
    · have hic : i∈C := Finset.mem_sdiff.mpr ⟨hir,hib⟩
      have hjc : j∈C := Finset.mem_sdiff.mpr ⟨hjr,hjb⟩
      have heq : (f ⟨i,hic⟩).val=(f ⟨j,hjc⟩).val := by rw [←hCq i hic,←hCq j hjc]; exact he
      have hh := f.injective (Subtype.ext heq)
      exact congrArg Subtype.val hh
  · intro i hir hin
    exact hBq i (Finset.mem_filter.mpr ⟨hir,hin⟩)
#print axioms extend_hole_pairing

/-- Unconditional geometry bridge: min(h,floor(u/2)) independent remote
swaps. The input gap condition is the absence of adjacent omissions. -/
theorem gap_cube_exists (S : Finset ℕ) (a b : ℕ) (hg : gapSafe S a b) :
    ∃ R : Finset ℕ,∃ q : ℕ→ℕ,
      R.card=min (holes S a b).card ((oneGaps S a b).card/2) ∧
      (∀ i∈R,i∈S) ∧ (∀ i∈R,q i∉S) ∧
      Set.InjOn q (↑R:Set ℕ) ∧
      ∀ U⊆R,gapSafe (moveMask S U (U.image q)) a b ∧
        (moveMask S U (U.image q)).card=S.card := by
  classical
  let m := min (holes S a b).card ((oneGaps S a b).card/2)
  have hm : 2*m≤(oneGaps S a b).card := by dsimp [m]; omega
  obtain ⟨R,hR,hRc,hn⟩ := choose_gap_nominees S a b m hm
  have hR' : ∀ i∈R,a < i ∧ i < b ∧ i∈S ∧ i-1∈S := by
    intro i hi
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp (hR hi)
    obtain ⟨hI,hsel⟩ := Finset.mem_filter.mp hmem
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega,by omega,hsel.1,hsel.2⟩
  have hcard : R.card≤(holes S a b).card := by rw [hRc]; exact min_le_left _ _
  obtain ⟨q,hq,hqi,hqrep⟩ := extend_hole_pairing R (holes S a b) (fun i=>i+1)
    (fun i=>i+1∉S) hcard
    (fun i hi hh=>Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr
      ⟨by have := hR' i hi;omega,by have := hR' i hi;omega⟩,hh⟩)
    (fun i hi j hj he=>by change i+1=j+1 at he; omega)
  have hqn : ∀ i∈R,q i∉S := fun i hi=>(Finset.mem_sdiff.mp (hq i hi)).2
  refine ⟨R,q,hRc,fun i hi=>(hR' i hi).2.2.1,hqn,hqi,?_⟩
  intro U hU
  have hh := remote_cube_safe S a b id q R hg
    (fun i hi=>⟨(hR' i hi).1,(hR' i hi).2.1,(hR' i hi).2.2.1⟩)
    hqn (fun i _ j _ he=>he) hqi hn
    (fun i hi=>⟨fun h=>False.elim (h (hR' i hi).2.2.2),hqrep i hi⟩) U hU
  simpa using hh
#print axioms gap_cube_exists

/-- The geometry alone guarantees exponentially many equal-cardinality
gap-valid selections, via an injection from all subsets of the nominated sites. -/
theorem gap_cube_card (S : Finset ℕ) (a b : ℕ) (hg : gapSafe S a b) :
    ∃ F : Finset (Finset ℕ),
      F.card=2^(min (holes S a b).card ((oneGaps S a b).card/2)) ∧
      ∀ A∈F,gapSafe A a b ∧ A.card=S.card := by
  classical
  obtain ⟨R,q,hRc,hR,hq,hqi,hall⟩ := gap_cube_exists S a b hg
  let F := R.powerset.image (fun U=>moveMask S U (U.image q))
  refine ⟨F,?_,?_⟩
  · have hi : Set.InjOn (fun U : Finset ℕ=>moveMask S U (U.image q)) (↑R.powerset : Set (Finset ℕ)) := by
      intro U hU V hV he
      have h := remote_cube_injective S id q R hR hq (fun i _ j _ he=>he)
      apply h (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV)
      simpa using he
    rw [Finset.card_image_of_injOn hi,Finset.card_powerset,hRc]
  · intro A hA
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
    exact hall U (Finset.mem_powerset.mp hU)
#print axioms gap_cube_card
