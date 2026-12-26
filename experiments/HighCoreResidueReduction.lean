import HighCorePowerScale
open scoped BigOperators
namespace Erdos287

/-- The isolated high sites may be chosen arbitrarily without
changing the geometry, once the core decisions cover all high
contacts and retain high endpoints. -/
theorem isolated_high_geometry (H C U V:Finset ℕ) (a M:ℕ)
    (hC:C⊆H) (hU:U⊆C) (hV:V⊆H\C)
    (hcontact:∀ n∈H,n+1∈H→n∈C ∧ n+1∈C)
    (ha:a∈H→a∈U) (hM:M∈H→M∈U)
    (hcover:∀ n∈C,n+1∈C→n∈U ∨ n+1∈U) :
    a∉H\(U∪V) ∧ M∉H\(U∪V) ∧ separatedHoles (H\(U∪V)) := by
  apply high_contact_cover_sufficient
  · exact Finset.union_subset (hU.trans hC) (hV.trans Finset.sdiff_subset)
  · intro hh;exact Finset.mem_union_left _ (ha hh)
  · intro hh;exact Finset.mem_union_left _ (hM hh)
  · intro n hn hn'
    obtain ⟨h1,h2⟩:=hcontact n hn hn'
    exact (hcover n h1 h2).imp (Finset.mem_union_left _) (Finset.mem_union_left _)

/-- Arithmetic target splits exactly into selected geometric core
and isolated high sites. No cross-coupling is introduced by the
gap condition. The residual modular targets may still be difficult. -/
theorem high_core_residue_split (H C U V P:Finset ℕ) (w:ℕ→ℕ) (m:ℕ→ℕ)
    (hC:C⊆H) (hU:U⊆C) (hV:V⊆H\C) :
    (∀ p∈P,m p∣∑ n∈U∪V,w n) ↔
    (∀ p∈P,(∑ n∈V,w n + ∑ n∈U,w n)≡0 [MOD m p]) := by
  have hd:Disjoint U V:=by
    apply Finset.disjoint_left.mpr
    intro n hn hnv
    exact (Finset.mem_sdiff.mp (hV hnv)).2 (hU hn)
  rw [Finset.sum_union hd]
  simp only [Nat.modEq_zero_iff_dvd,add_comm]
#print axioms isolated_high_geometry
#print axioms high_core_residue_split
end Erdos287
