import HighMaskZeroFreeBound
import HighQuotientDisjoint
import CompactProtectedGeometry
open scoped BigOperators
namespace Erdos287
/-- For low quotient precision, the elementary zero-free prefix
bound controls a whole high row, without any Fourier assumptions. -/
theorem high_quotient_zero_free_actual (M B a p j:ℕ) (A:Finset ℕ)
    (hB:B≤M) (hBsq:M≤B*B) (hp:p.Prime) (hj:B<p^j)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hmax:∀ S⊆Finset.Icc a M,compactGapSafe S a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card):
    (((Finset.Icc a M\A).filter (fun d=>p^j∣d∧0<d)).card)+1≤p^(Nat.log p M-Nat.log p B) := by
  classical
  let Q:=p^(Nat.log p M-Nat.log p B)
  let H:=(Finset.Icc a M\A).filter (fun d=>p^j∣d∧0<d)
  letI :NeZero Q:=⟨(pow_pos hp.pos _).ne'⟩
  have hpos:0∉H:=by simp [H]
  have hzero:∀ T⊆H,T.Nonempty→(∑ d∈T,((Nat.lcmUpto M/d:ℕ):ZMod Q))≠0:=by
    intro T hT hne hz
    have hT':T⊆Finset.Icc a M\A:=hT.trans (Finset.filter_subset _ _)
    have hdiv:Q∣∑ d∈T,Nat.lcmUpto M/d:=by
      rw [←Nat.cast_sum] at hz
      exact (ZMod.natCast_eq_zero_iff _ _).1 hz
    have hprops:∀ d∈T,0<d∧d≤M∧p^j∣d:=by
      intro d hd
      obtain ⟨hm,hdi,hp⟩:=Finset.mem_filter.mp (hT hd)
      exact ⟨hp,(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).2,hdi⟩
    have hnew:=high_quotient_all_other_rows_zero M B p j T hB hBsq hp hj hprops hdiv
    have hdis:Disjoint A T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp (hT' ht)).2 hd)
    have hsum:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A∪T,Nat.lcmUpto M/d:=by
      rw [Finset.sum_union hdis]
      exact dvd_add hpass hnew
    have hgeo:compactGapSafe (A∪T) a M:=by
      exact ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,fun d hd hM=>(hg.2.2 d hd hM).imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
    have hcard:=hmax (A∪T) (Finset.union_subset hA (hT'.trans Finset.sdiff_subset)) hgeo hsum
    rw [Finset.card_union_of_disjoint hdis] at hcard
    have hpos:=Finset.card_pos.mpr hne
    omega
  have h:=zero_free_card_bound H (fun d=>((Nat.lcmUpto M/d:ℕ):ZMod Q)) hpos hzero
  simpa [ZMod.card,Q,H] using h
#print axioms high_quotient_zero_free_actual
end Erdos287
