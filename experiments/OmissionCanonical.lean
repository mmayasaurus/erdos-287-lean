module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace Erdos287
open scoped BigOperators

def IndependentSites (O : Finset Nat) : Prop :=
  ∀ d∈O,d+1∉O

def reciprocalMass (O : Finset Nat) : ℚ :=
  ∑ d∈O,1/(d:ℚ)

def closedNeighborhood (B : Finset Nat) : Finset Nat :=
  B∪B.image (·+1)∪B.image (·-1)

/-- Every maximum-cardinality independent omission set with a fixed
    reciprocal mass blocks every legal equal-mass replacement. -/
theorem canonical_trade_blocked (O A B U : Finset Nat)
    (hO : IndependentSites O) (hB : IndependentSites B)
    (hsub : A⊆O) (hOsub : O⊆U) (hBsub : B⊆U)
    (hcard : A.card<B.card) (hMass : reciprocalMass A=reciprocalMass B)
    (hmax : ∀ O'⊆U,IndependentSites O' → reciprocalMass O'=reciprocalMass O → O'.card≤O.card) :
    ¬Disjoint (O\A) (closedNeighborhood B) := by
  classical
  intro hdis
  let C := O\A
  have hd : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hdis hx (Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inl hy))))
  have hind : IndependentSites (C∪B) := by
    intro d hd' hd1
    rcases Finset.mem_union.mp hd' with hc|hb
    · rcases Finset.mem_union.mp hd1 with hc'|hb'
      · exact hO d (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc').1
      · have hh : d∈B.image (·-1) := Finset.mem_image.mpr ⟨d+1,hb',by omega⟩
        exact Finset.disjoint_left.mp hdis hc (Finset.mem_union.mpr (Or.inr hh))
    · rcases Finset.mem_union.mp hd1 with hc'|hb'
      · have hh : d+1∈B.image (·+1) := Finset.mem_image.mpr ⟨d,hb,rfl⟩
        exact Finset.disjoint_left.mp hdis hc' (Finset.mem_union.mpr
           (Or.inl (Finset.mem_union.mpr (Or.inr hh))))
      · exact hB d hb hb'
  have hOeq : reciprocalMass C+reciprocalMass A=reciprocalMass O := by
    unfold reciprocalMass
    have hdis' : Disjoint C A := Finset.disjoint_left.mpr
      (fun x hx ha=>(Finset.mem_sdiff.mp hx).2 ha)
    rw [← Finset.sum_union hdis']
    have h : C∪A=O := Finset.sdiff_union_of_subset hsub
    rw [h]
  have hnew : reciprocalMass (C∪B)=reciprocalMass O := by
    unfold reciprocalMass
    rw [Finset.sum_union hd]
    change reciprocalMass C+reciprocalMass B=reciprocalMass O
    rw [←hMass]
    exact hOeq
  have hl := hmax (C∪B) (Finset.union_subset ((Finset.sdiff_subset).trans hOsub) hBsub) hind hnew
  rw [Finset.card_union_of_disjoint hd,show C.card=O.card-A.card from Finset.card_sdiff_of_subset hsub] at hl
  have ha := Finset.card_le_card hsub
  omega

/-- Any independent set with a given mass inside a finite ground set
    has a representative with maximum cardinality. -/
theorem canonical_omission_exists (O U : Finset Nat) (hO : IndependentSites O) (hsub : O⊆U) :
    ∃ C⊆U,IndependentSites C ∧ reciprocalMass C=reciprocalMass O ∧
      ∀ C'⊆U,IndependentSites C' → reciprocalMass C'=reciprocalMass C → C'.card≤C.card := by
  classical
  let F := U.powerset.filter (fun C=>IndependentSites C ∧ reciprocalMass C=reciprocalMass O)
  have hF : F.Nonempty := ⟨O,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hO,rfl⟩⟩
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hCs,hCind,hCmass⟩ := Finset.mem_filter.mp hC
  refine ⟨C,Finset.mem_powerset.mp hCs,hCind,hCmass,?_⟩
  intro C' hC' hCI hCM
  exact hmax C' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC',hCI,hCM.trans hCmass⟩)

/-- General two-term split, useful with close factors of n². -/
theorem reciprocal_split_identity (n d : ℚ) (hn : n≠0) (hd : d≠0)
    (hnd : n+d≠0) :
    1/n=1/(n+d)+1/(n+n^2/d) := by
  have hh : n+n^2/d=n*(n+d)/d := by field_simp;ring
  rw [hh]
  field_simp

theorem canonical_split_blocked (O U : Finset Nat) (n b c : Nat)
    (hO : IndependentSites O) (hsub : O⊆U) (hn : n∈O)
    (hb : b∈U) (hc : c∈U) (hbc : b+1<c)
    (hMass : 1/(n:ℚ)=1/(b:ℚ)+1/(c:ℚ))
    (hmax : ∀ O'⊆U,IndependentSites O' → reciprocalMass O'=reciprocalMass O → O'.card≤O.card) :
    ¬Disjoint (O.erase n) (closedNeighborhood {b,c}) := by
  have hB : IndependentSites ({b,c}:Finset Nat) := by
    intro d hd hd1
    simp at hd hd1
    omega
  have hCard : ({n}:Finset Nat).card < ({b,c}:Finset Nat).card := by simp [show b≠c by omega]
  have hMass' : reciprocalMass {n}=reciprocalMass {b,c} := by
    simpa [reciprocalMass,show b≠c by omega] using hMass
  have h := canonical_trade_blocked O {n} {b,c} U hO hB (by simpa using hn)
    hsub (by intro x hx; simp at hx; rcases hx with rfl|rfl; exact hb; exact hc) hCard hMass' hmax
  simpa [Finset.sdiff_singleton_eq_erase] using h


/-- A gap-valid chosen set can be expressed as a complement of an
    independent omission set with the required harmonic deficit. -/
theorem complement_mass (U O : Finset Nat) (h : O⊆U) :
    reciprocalMass (U\O)+reciprocalMass O=reciprocalMass U := by
  unfold reciprocalMass
  have hd : Disjoint (U\O) O := Finset.disjoint_left.mpr
    (fun x hx ho =>(Finset.mem_sdiff.mp hx).2 ho)
  rw [←Finset.sum_union hd,Finset.sdiff_union_of_subset h]

theorem canonical_deficit_exists (U O : Finset Nat)
    (hO : IndependentSites O) (hsub : O⊆U)
    (hsum : reciprocalMass (U\O)=1) :
    ∃ C⊆U,IndependentSites C ∧ reciprocalMass (U\C)=1 ∧
      ∀ C'⊆U,IndependentSites C' → reciprocalMass (U\C')=1 → C'.card≤C.card := by
  obtain ⟨C,hC,hind,hm,hmax⟩ := canonical_omission_exists O U hO hsub
  have ho := complement_mass U O hsub
  have hc := complement_mass U C hC
  have hs : reciprocalMass (U\C)=1 := by linarith
  refine ⟨C,hC,hind,hs,?_⟩
  intro C' hC' hind' hs'
  have he := complement_mass U C' hC'
  exact hmax C' hC' hind' (by linarith)

/-- Entropy barrier: any subset is the union of an even and an odd
    independent set. This pointwise decomposition is exact. -/
theorem parity_independent_partition (S : Finset Nat) :
    ∃ A B : Finset Nat,IndependentSites A ∧ IndependentSites B ∧
        Disjoint A B ∧ A∪B=S := by
  let A := S.filter (fun d=>d%2=0)
  let B := S.filter (fun d=>d%2=1)
  have hA : IndependentSites A := by
    intro d hd he
    have h := (Finset.mem_filter.mp hd).2
    have hh := (Finset.mem_filter.mp he).2
    omega
  have hB : IndependentSites B := by
    intro d hd he
    have h := (Finset.mem_filter.mp hd).2
    have hh := (Finset.mem_filter.mp he).2
    omega
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro d ha hb
    have h := (Finset.mem_filter.mp ha).2
    have hh := (Finset.mem_filter.mp hb).2
    omega
  refine ⟨A,B,hA,hB,hd,?_⟩
  ext d
  simp only [A,B,Finset.mem_union,Finset.mem_filter]
  constructor
  · exact fun h=>h.elim And.left And.left
  · intro hd
    have h : d%2=0∨d%2=1 := by omega
    exact h.elim (fun h=>Or.inl ⟨hd,h⟩) (fun h=>Or.inr ⟨hd,h⟩)


/-- Endpoints (or any other fixed selected sites) can be held outside
    the movable omission ground set W. -/
theorem canonical_with_fixed_selected (U W O : Finset Nat)
    (hW : W⊆U) (hO : IndependentSites O) (hsub : O⊆W)
    (hsum : reciprocalMass (U\O)=1) :
    ∃ C⊆W,IndependentSites C ∧ reciprocalMass (U\C)=1 ∧
      ∀ C'⊆W,IndependentSites C' → reciprocalMass (U\C')=1 → C'.card≤C.card := by
  obtain ⟨C,hC,hind,hm,hmax⟩ := canonical_omission_exists O W hO hsub
  have ho := complement_mass U O (hsub.trans hW)
  have hc := complement_mass U C (hC.trans hW)
  have hs : reciprocalMass (U\C)=1 := by linarith
  refine ⟨C,hC,hind,hs,?_⟩
  intro C' hC' hind' hs'
  have he := complement_mass U C' (hC'.trans hW)
  exact hmax C' hC' hind' (by linarith)

#print axioms canonical_with_fixed_selected

#print axioms canonical_deficit_exists
#print axioms parity_independent_partition


/-- If we instead minimize the number of omissions, equal-mass merging
    is forbidden whenever it is compatible with the surrounding sites. -/
theorem canonical_merge_blocked (O A B U : Finset Nat)
    (hO : IndependentSites O) (hB : IndependentSites B)
    (hsub : A⊆O) (hOsub : O⊆U) (hBsub : B⊆U)
    (hcard : B.card<A.card) (hMass : reciprocalMass A=reciprocalMass B)
    (hmin : ∀ O'⊆U,IndependentSites O' → reciprocalMass O'=reciprocalMass O → O.card≤O'.card) :
    ¬Disjoint (O\A) (closedNeighborhood B) := by
  classical
  intro hdis
  let C := O\A
  have hd : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hdis hx (Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inl hy))))
  have hind : IndependentSites (C∪B) := by
    intro d hd' hd1
    rcases Finset.mem_union.mp hd' with hc|hb
    · rcases Finset.mem_union.mp hd1 with hc'|hb'
      · exact hO d (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc').1
      · have hh : d∈B.image (·-1) := Finset.mem_image.mpr ⟨d+1,hb',by omega⟩
        exact Finset.disjoint_left.mp hdis hc (Finset.mem_union.mpr (Or.inr hh))
    · rcases Finset.mem_union.mp hd1 with hc'|hb'
      · have hh : d+1∈B.image (·+1) := Finset.mem_image.mpr ⟨d,hb,rfl⟩
        exact Finset.disjoint_left.mp hdis hc' (Finset.mem_union.mpr
           (Or.inl (Finset.mem_union.mpr (Or.inr hh))))
      · exact hB d hb hb'
  have hOeq : reciprocalMass C+reciprocalMass A=reciprocalMass O := by
    unfold reciprocalMass
    have hdis' : Disjoint C A := Finset.disjoint_left.mpr
      (fun x hx ha=>(Finset.mem_sdiff.mp hx).2 ha)
    rw [← Finset.sum_union hdis']
    have h : C∪A=O := Finset.sdiff_union_of_subset hsub
    rw [h]
  have hnew : reciprocalMass (C∪B)=reciprocalMass O := by
    unfold reciprocalMass
    rw [Finset.sum_union hd]
    change reciprocalMass C+reciprocalMass B=reciprocalMass O
    rw [←hMass]
    exact hOeq
  have hl := hmin (C∪B) (Finset.union_subset ((Finset.sdiff_subset).trans hOsub) hBsub) hind hnew
  rw [Finset.card_union_of_disjoint hd,show C.card=O.card-A.card from Finset.card_sdiff_of_subset hsub] at hl
  have ha := Finset.card_le_card hsub
  omega

#print axioms canonical_merge_blocked

#print axioms canonical_trade_blocked
#print axioms canonical_omission_exists
#print axioms reciprocal_split_identity
#print axioms canonical_split_blocked
end Erdos287
