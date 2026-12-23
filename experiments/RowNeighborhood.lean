module
public import PairCorrelationReduction
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287

/-- Each forced internal omission forces both neighboring sites present. -/
theorem omission_forces_neighbors (xs : List Nat) (d a M : Nat)
    (hgap : smallGaps xs) (ha : a∈xs) (hm : M∈xs)
    (hl : a<d-1) (hr : d+1<M) (h : d∉xs) :
    d-1∈xs ∧ d+1∈xs := by
  constructor
  · by_contra hn
    have he : d-1+1=d := by omega
    apply no_internal_two_omissions xs (d-1) hgap ⟨a,ha,hl⟩
      ⟨M,hm,by omega⟩ hn
    simpa [he] using h
  · by_contra hn
    exact no_internal_two_omissions xs d hgap ⟨a,ha,by omega⟩
      ⟨M,hm,hr⟩ h hn

/-- An entire row of omissions with pairwise distance at least three
    forces twice as many distinct selected sites. -/
theorem separated_omission_neighbors (xs : List Nat) (O : Finset Nat) (a M : Nat)
    (hg : smallGaps xs) (ha : a∈xs) (hm : M∈xs)
    (hint : ∀ d∈O, a<d-1 ∧ d+1<M)
    (habs : ∀ d∈O,d∉xs)
    (hsep : ∀ d∈O,∀ e∈O,d≠e→d+3≤e ∨ e+3≤d) :
    2*O.card ≤ xs.toFinset.card := by
  let L := O.image (·-1)
  let R := O.image (·+1)
  have hL : L.card=O.card := Finset.card_image_of_injOn (by
    intro d hd e he h
    have h₁ := (hint d hd).1
    have h₂ := (hint e he).1
    change d-1=e-1 at h
    omega)
  have hR : R.card=O.card := Finset.card_image_of_injOn (by
    intro d hd e he h
    change d+1=e+1 at h
    omega)
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp hd
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp he
    change u-1=d at hu'
    change v+1=d at hv'
    have hne : u≠v := by omega
    have hh := hsep u hu v hv hne
    omega
  have hsub : L∪R⊆xs.toFinset := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (omission_forces_neighbors xs u a M hg ha hm (hint u hu).1 (hint u hu).2 (habs u hu)).1
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (omission_forces_neighbors xs u a M hg ha hm (hint u hu).1 (hint u hu).2 (habs u hu)).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hL,hR] at hc
  omega

/-- A row of forbidden multiples p contributes disjoint pairs of
    required neighbors if p≥3. -/
theorem prime_row_neighbor_count (xs : List Nat) (O : Finset Nat) (a M p : Nat)
    (hg : smallGaps xs) (ha : a∈xs) (hm : M∈xs)
    (hint : ∀ d∈O, a<d-1 ∧ d+1<M)
    (habs : ∀ d∈O,d∉xs)
    (hp : 3≤p) (hrow : ∀ d∈O,p∣d) :
    2*O.card≤xs.toFinset.card := by
  apply separated_omission_neighbors xs O a M hg ha hm hint habs
  intro d hd e he hne
  have hdp := hrow d hd
  have hep := hrow e he
  rcases Nat.le_total d e with h|h
  · have hh : d<e := by omega
    have hdiv := Nat.dvd_sub hep hdp
    have hle := Nat.le_of_dvd (by omega : 0<e-d) hdiv
    omega
  · have hh : e<d := by omega
    have hdiv := Nat.dvd_sub hdp hep
    have hle := Nat.le_of_dvd (by omega : 0<d-e) hdiv
    omega

/-- A separated omission set in an internal interval consumes two
    neighboring slots per omission; thus each omission needs three sites. -/
theorem separated_omission_interval_capacity (xs : List Nat) (O : Finset Nat) (a M : Nat)
    (hg : smallGaps xs) (ha : a∈xs) (hm : M∈xs)
    (hint : ∀ d∈O, a<d-1 ∧ d+1<M)
    (habs : ∀ d∈O,d∉xs)
    (hsep : ∀ d∈O,∀ e∈O,d≠e→d+3≤e ∨ e+3≤d) :
    3*O.card≤M+1-a := by
  let L := O.image (·-1)
  let R := O.image (·+1)
  have hL : L.card=O.card := Finset.card_image_of_injOn (by
    intro d hd e he h
    have h₁ := (hint d hd).1
    have h₂ := (hint e he).1
    change d-1=e-1 at h
    omega)
  have hR : R.card=O.card := Finset.card_image_of_injOn (by
    intro d hd e he h
    change d+1=e+1 at h
    omega)
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp hd
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp he
    change u-1=d at hu'
    change v+1=d at hv'
    have hne : u≠v := by omega
    have hh := hsep u hu v hv hne
    omega
  have hdisO : Disjoint O (L∪R) := by
    apply Finset.disjoint_left.mpr
    intro d hd hLR
    rcases Finset.mem_union.mp hLR with h|h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact habs _ hd (omission_forces_neighbors xs u a M hg ha hm (hint u hu).1 (hint u hu).2 (habs u hu)).1
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact habs _ hd (omission_forces_neighbors xs u a M hg ha hm (hint u hu).1 (hint u hu).2 (habs u hu)).2
  have hsub : O∪(L∪R)⊆Finset.Icc a M := by
    intro d hd
    rcases Finset.mem_union.mp hd with h|h
    · have := hint d h
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        have := hint u hu
        apply Finset.mem_Icc.mpr
        change a≤u-1 ∧ u-1≤M
        omega
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        have := hint u hu
        apply Finset.mem_Icc.mpr
        change a≤u+1 ∧ u+1≤M
        omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisO,Finset.card_union_of_disjoint hdis,hL,hR,Nat.card_Icc] at hc
  omega

#print axioms separated_omission_interval_capacity
#print axioms prime_row_neighbor_count
#print axioms omission_forces_neighbors
#print axioms separated_omission_neighbors
end Erdos287
