import MinimalClearRowBound
import ClearMassCover
open scoped BigOperators
namespace Erdos287

/-- In a minimal high-congruence mask no clear site can be inactive
    in every row. Deleting just that site would preserve all residues. -/
theorem minimal_clear_active
    (rows : Finset ℕ) (m : ℕ→ℕ) (a b D : ℕ)
    (hex : ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      ∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) :
    ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      (∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) ∧
      clearSites S a b⊆rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)) := by
  classical
  let U := Finset.Icc a b
  let P := fun S : Finset ℕ=>gapSafe S a b ∧ ∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)
  obtain ⟨S,hS,hP,hm⟩ := exists_card_min_mask (U:=U) (P:=P) hex
  refine ⟨S,hS,hP.1,hP.2,?_⟩
  intro n hn
  have hnS := (Finset.mem_filter.mp hn).1
  have hclear := (Finset.mem_filter.mp hn).2
  by_contra hno
  have hzero : ∀ r∈rows,m r∣D/n := by
    intro r hr
    by_contra hz
    exact hno (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hS hnS,hz⟩⟩)
  have hgeom : gapSafe (S\{n}) a b :=
    clear_parity_delete_safe S {n} a b (n%2) hP.1 (by
      intro t ht
      have he : t=n := Finset.mem_singleton.mp ht
      subst t
      exact ⟨hclear,rfl⟩)
  have hrows : ∀ r∈rows,(∑ t∈S\{n},D/t)%(m r)=D%(m r) := by
    intro r hr
    have hZ : ((D/n:ℕ):ZMod (m r))=0 := (ZMod.natCast_eq_zero_iff _ _).2 (hzero r hr)
    have he := Finset.sum_sdiff (f:=fun t=>((D/t:ℕ):ZMod (m r))) (Finset.singleton_subset_iff.mpr hnS)
    rw [Finset.sum_singleton,hZ,add_zero,←Nat.cast_sum,←Nat.cast_sum] at he
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).trans (hP.2 r hr)
  have hc := hm (S\{n}) (Finset.sdiff_subset.trans hS) ⟨hgeom,hrows⟩
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hnS),Finset.card_singleton] at hc
  have hp := Finset.card_pos.mpr ⟨n,hnS⟩
  omega

#print axioms minimal_clear_active
end Erdos287
