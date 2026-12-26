import FrozenEnvelopeInterior
import FrozenRowsPrimeInstantiation
open scoped BigOperators
namespace GreedyPrefixPack
/-- Convert actual frozen hole sets into optional-hole enumerations.
The exact allowed sequence can include all legal optional sites or
any complete enumeration of the surviving pool. -/
theorem enumerate_optional (U F D S : Finset ℕ) (N h : ℕ) (v : ℕ→ℕ)
    (hv : StrictMono v) (hcov : ∀ n∈U\(D∪blocked F),∃ i < N,v i=n)
    (hSU : S⊆U) (hSF : F⊆S) (hSc : S.card=h+F.card)
    (hSi : ∀ n∈S,n+1∉S)
    (hSfree : ∀ n∈S\F,n∉D∪blocked F) :
    ∃ x : Fin h→ℕ,ConditionedHoles.feasible v N h x ∧ F∪ConditionedHoles.optional v x=S := by
  classical
  let Q := S\F
  have hQc : Q.card=h := by
    rw [Finset.card_sdiff_of_subset hSF,hSc];omega
  have hQsub : Q⊆U\(D∪blocked F) := by
    intro n hn
    exact Finset.mem_sdiff.mpr ⟨hSU (Finset.mem_sdiff.mp hn).1,hSfree n hn⟩
  have hQind : ∀ n∈Q,n+1∉Q := fun n hn hm=>hSi _ (Finset.mem_sdiff.mp hn).1 (Finset.mem_sdiff.mp hm).1
  obtain ⟨g,hg,hge⟩ := independent_pack U Q (fun n hn=>(Finset.mem_sdiff.mp (hQsub hn)).1) hQind
  have hgw : ∀ j : Fin Q.card,∃ i < N,v i=g j := by
    intro j
    have hj : g j∈sites g := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact hcov _ (hQsub ((Finset.ext_iff.mp hge _).mp hj))
  choose q hqN hqv using hgw
  let x : Fin h→ℕ := fun j=>q ⟨j.val,by rw [hQc];exact j.isLt⟩
  have hx : ConditionedHoles.feasible v N h x := by
    constructor
    · intro i; exact hqN _
    · intro i j hij
      dsimp [x]
      rw [hqv,hqv]
      exact hg.2 _ _ hij
  refine ⟨x,hx,?_⟩
  have hopt : ConditionedHoles.optional v x=Q := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
      have hh : v (x i)=g ⟨i.val,by rw [hQc];exact i.isLt⟩ := hqv _
      rw [hh]
      exact (Finset.ext_iff.mp hge _).mp (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    · intro hn
      have hh : n∈sites g := (Finset.ext_iff.mp hge _).mpr hn
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
      let i : Fin h := ⟨j.val,by rw [←hQc];exact j.isLt⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hqv j⟩
  rw [hopt]
  exact Finset.union_sdiff_of_subset hSF
#print axioms enumerate_optional
end GreedyPrefixPack
