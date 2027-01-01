import XingCompatibleReserveFill
import HighMaskMaximal
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- A maximal compatible mask contains every denominator on the exact
odd grid, independently of the geometry of its omitted neighbors. -/
theorem xing_maximal_grid_contains (A:Finset ℕ) (a M Y:ℕ)
    (ha:0<a) (hY:Y≤M) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n)
    (hm:∀ T⊆Finset.Icc a M,gapSafe T a M→
      (Nat.lcmUpto M/xingOddLCM Y∣∑ n∈T,Nat.lcmUpto M/n)→T.card≤A.card):
    ∀ n∈Finset.Icc a M,n∣xingOddLCM Y→n∈A := by
  intro n hn hd
  by_contra! hnot
  have hpos:0<n:=ha.trans_le (Finset.mem_Icc.mp hn).1
  have hpass:=xing_grid_union_compat A {n} Y M hY (fun m hm=>by
    have he:m=n:=Finset.mem_singleton.mp hm
    subst m
    exact ⟨hpos,hd⟩) hp
  have hgeo:gapSafe (A∪{n}) a M:=by
    refine ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,?_⟩
    intro i hi hj
    exact (hg.2.2 i hi hj).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  have hsub:A∪{n}⊆Finset.Icc a M:=Finset.union_subset hA (Finset.singleton_subset_iff.mpr hn)
  have hc:=hm _ hsub hgeo hpass
  rw [Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem hnot] at hc
  omega

/-- Compatibility plus gap geometry can always be upgraded to
full occupation of the smooth reserve. This does not protect the
neighbors, which still require separate arithmetic information. -/
theorem xing_exists_full_grid_mask (a M Y:ℕ) (ha:0<a) (hY:Y≤M)
    (hex:∃ A⊆Finset.Icc a M,gapSafe A a M∧
      Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    ∃ A⊆Finset.Icc a M,gapSafe A a M∧
      (Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n)∧
      ∀ n∈Finset.Icc a M,n∣xingOddLCM Y→n∈A := by
  obtain ⟨A,hA,hp,hm⟩:=exists_card_max_mask hex
  exact ⟨A,hA,hp.1,hp.2,xing_maximal_grid_contains A a M Y ha hY hA hp.1 hp.2
    (fun T hT hg hq=>hm T hT ⟨hg,hq⟩)⟩

#print axioms xing_maximal_grid_contains
#print axioms xing_exists_full_grid_mask
end
end Erdos287
