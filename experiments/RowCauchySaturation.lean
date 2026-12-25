module
public import RowSaturationBarrier
public import Mathlib.Combinatorics.Additive.CauchyDavenport
@[expose] public section
open scoped Pointwise
namespace Erdos287

/-- Repeated two-choice blocks in a prime field grow the attainable
residue set by at least one per block. This gives a fully formal
saturation criterion, weaker than the restricted-sumset bound. -/
def residueChoices (p : ℕ) (L : List (ZMod p)) : Finset (ZMod p) :=
  match L with
  | []=>{0}
  | w::rest=>({0,w}:Finset (ZMod p))+residueChoices p rest

theorem residueChoices_nonempty (p : ℕ) (L : List (ZMod p)) :
    (residueChoices p L).Nonempty := by
  induction L with
  | nil=>simp [residueChoices]
  | cons w L ih=>
    simp only [residueChoices]
    exact Finset.Nonempty.add (by simp) ih

theorem residueChoices_card_lower (p : ℕ) (hp : p.Prime) (L : List (ZMod p))
    (hn : ∀ w∈L,w≠0) :
    min p (L.length+1)≤(residueChoices p L).card := by
  induction L with
  | nil=>
    simp [residueChoices]
  | cons w L ih=>
    have hw := hn w (by simp)
    have hh := ih (fun v hv=>hn v (by simp [hv]))
    have hpair : ({0,w}:Finset (ZMod p)).card=2 := by simp [hw,Ne.symm hw]
    have hc := ZMod.cauchy_davenport hp (s:=({0,w}:Finset (ZMod p)))
      (t:=residueChoices p L) (by simp) (residueChoices_nonempty p L)
    rw [hpair] at hc
    simp only [residueChoices,List.length_cons]
    omega

theorem residueChoices_full (p : ℕ) (hp : p.Prime) (L : List (ZMod p))
    (hn : ∀ w∈L,w≠0) (hL : p≤L.length+1) :
    ∀ r : ZMod p,r∈residueChoices p L := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc := residueChoices_card_lower p hp L hn
  rw [min_eq_left hL] at hc
  have hcard : (residueChoices p L).card = Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact le_antisymm (by simpa using Finset.card_le_univ (s:=residueChoices p L)) hc
  have he := Finset.eq_univ_of_card (residueChoices p L) hcard
  intro r
  simp [he]

#print axioms residueChoices_card_lower
#print axioms residueChoices_full
end Erdos287

namespace Erdos287
/-- A list of independent local block menus. Unlike binary sites,
a k-choice block may contribute k distinct residues. -/
def blockResidues (p : ℕ) : List (Finset (ZMod p))→Finset (ZMod p)
  | []=>{0}
  | B::L=>B+blockResidues p L

def blockSurplus (p : ℕ) (L : List (Finset (ZMod p))) : ℕ :=
  (L.map fun B=>B.card-1).sum

theorem blockResidues_nonempty (p : ℕ) (L : List (Finset (ZMod p)))
    (h : ∀ B∈L,B.Nonempty) : (blockResidues p L).Nonempty := by
  induction L with
  | nil=>simp [blockResidues]
  | cons B L ih=>exact Finset.Nonempty.add (h B (by simp)) (ih (fun B hb=>h B (by simp [hb])))

theorem blockResidues_card_lower (p : ℕ) (hp : p.Prime) (L : List (Finset (ZMod p)))
    (h : ∀ B∈L,B.Nonempty) :
    min p (blockSurplus p L+1)≤(blockResidues p L).card := by
  induction L with
  | nil=>simp [blockResidues,blockSurplus]
  | cons B L ih=>
    have hB := h B (by simp)
    have hR : ∀ B∈L,B.Nonempty := fun B hb=>h B (by simp [hb])
    have hc := ZMod.cauchy_davenport hp (s:=B) (t:=blockResidues p L) hB (blockResidues_nonempty p L hR)
    have hbound := ih hR
    have hpB := Finset.card_pos.mpr hB
    simp only [blockResidues,blockSurplus,List.map_cons,List.sum_cons] at *
    omega

theorem blockResidues_full (p : ℕ) (hp : p.Prime) (L : List (Finset (ZMod p)))
    (h : ∀ B∈L,B.Nonempty) (hL : p≤blockSurplus p L+1) :
    ∀ r : ZMod p,r∈blockResidues p L := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc := blockResidues_card_lower p hp L h
  rw [min_eq_left hL] at hc
  have hcard : (blockResidues p L).card=Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact le_antisymm (by simpa using Finset.card_le_univ (s:=blockResidues p L)) hc
  rw [Finset.eq_univ_of_card _ hcard]
  simp

#print axioms blockResidues_card_lower
#print axioms blockResidues_full
end Erdos287

namespace Erdos287
/-- Independent two-site blocks with exactly one chosen yield a
two-element menu unless their inverse coefficients coincide. This
keeps an exact cardinality constraint while growing residue support. -/
theorem pairBlock_card (p : ℕ) (u v : ZMod p) (h : u≠v) :
    ({u,v}:Finset (ZMod p)).card=2 := by simp [h]

theorem pairBlock_saturation (p : ℕ) (hp : p.Prime) (L : List (ZMod p×ZMod p))
    (hne : ∀ x∈L,x.1≠x.2) (hL : p≤L.length+1) :
    ∀ r : ZMod p,r∈blockResidues p (L.map fun x=>({x.1,x.2}:Finset (ZMod p))) := by
  apply blockResidues_full p hp
  · intro B hB
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hB
    simp
  · have aux : ∀ X : List (ZMod p×ZMod p), (∀ x∈X,x.1≠x.2) →
          blockSurplus p (X.map fun x=>({x.1,x.2}:Finset (ZMod p)))=X.length := by
      intro X
      induction X with
      | nil=>simp [blockSurplus]
      | cons x X ih=>
        intro hx
        have h := hx x (by simp)
        have hh := ih (fun x hx'=>hx x (by simp [hx']))
        simp only [List.map_cons,blockSurplus,List.sum_cons,List.length_cons]
        rw [pairBlock_card p _ _ h]
        change 2-1+blockSurplus p (X.map fun x=>({x.1,x.2}:Finset (ZMod p)))=X.length+1
        rw [hh];omega
    have he := aux L hne
    rwa [he]
#print axioms pairBlock_saturation
end Erdos287
