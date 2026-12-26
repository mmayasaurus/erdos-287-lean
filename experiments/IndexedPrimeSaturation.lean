import RowCauchySaturation
open scoped BigOperators Pointwise
namespace Erdos287

/-- Separate denominator sites may carry equal residues; no
distinct-coefficient assumption is necessary. -/
def indexedResidueMenu (p:ℕ) (J:Finset ℕ) (w:ℕ→ZMod p):Finset (ZMod p):=
  J.powerset.image fun S=>∑ n∈S,w n

theorem indexed_residue_menu_insert (p:ℕ) (J:Finset ℕ) (w:ℕ→ZMod p) (n:ℕ)
    (hn:n∉J):
    ({0,w n}:Finset (ZMod p))+indexedResidueMenu p J w⊆indexedResidueMenu p (insert n J) w := by
  classical
  intro v hv
  obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hv
  obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hb
  have hSJ:=Finset.mem_powerset.mp hS
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact Finset.mem_image.mpr ⟨S,Finset.mem_powerset.mpr (hSJ.trans (Finset.subset_insert _ _)),by simp⟩
  · have ha':a=w n:=Finset.mem_singleton.mp ha
    subst a
    refine Finset.mem_image.mpr ⟨insert n S,Finset.mem_powerset.mpr (Finset.insert_subset_insert _ hSJ),?_⟩
    rw [Finset.sum_insert (fun h=>hn (hSJ h))]

theorem indexed_residue_saturation (p:ℕ) (hp:p.Prime) (J:Finset ℕ) (w:ℕ→ZMod p)
    (hn:∀ n∈J,w n≠0) :
    min p (J.card+1)≤(indexedResidueMenu p J w).card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [indexedResidueMenu]
  | insert n J hnJ ih =>
    have hnon:w n≠0:=hn n (Finset.mem_insert_self _ _)
    have hc:=ih (fun q hq=>hn q (Finset.mem_insert_of_mem hq))
    have hpair:({0,w n}:Finset (ZMod p)).card=2:=by simp [hnon,Ne.symm hnon]
    have hne:(indexedResidueMenu p J w).Nonempty:=⟨0,Finset.mem_image.mpr ⟨∅,by simp,by simp⟩⟩
    have ht:=ZMod.cauchy_davenport hp (s:=({0,w n}:Finset (ZMod p))) (t:=indexedResidueMenu p J w) (by simp) hne
    rw [hpair] at ht
    have hh:=ht.trans (Finset.card_le_card (indexed_residue_menu_insert p J w n hnJ))
    rw [Finset.card_insert_of_notMem hnJ]
    omega

theorem indexed_residue_full (p:ℕ) (hp:p.Prime) (J:Finset ℕ) (w:ℕ→ZMod p)
    (hn:∀ n∈J,w n≠0) (hc:p≤J.card+1) :
    ∀ r:ZMod p,∃ S⊆J,∑ n∈S,w n=r := by
  classical
  haveI:NeZero p:=⟨hp.ne_zero⟩
  have hh:=indexed_residue_saturation p hp J w hn
  rw [min_eq_left hc] at hh
  have hcard:(indexedResidueMenu p J w).card=Fintype.card (ZMod p):=by
    rw [ZMod.card]
    exact le_antisymm (by simpa using Finset.card_le_univ (s:=indexedResidueMenu p J w)) hh
  have hfull:=Finset.eq_univ_of_card _ hcard
  intro r
  have hr:r∈indexedResidueMenu p J w:=by rw [hfull];simp
  obtain ⟨S,hS,hs⟩:=Finset.mem_image.mp hr
  exact ⟨S,Finset.mem_powerset.mp hS,hs⟩
#print axioms indexed_residue_menu_insert
#print axioms indexed_residue_saturation
#print axioms indexed_residue_full
end Erdos287
