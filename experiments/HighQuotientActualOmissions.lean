import HighQuotientDisjoint
import HighMaskMaximal
import CompactProtectedGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- A maximal passing high mask has zero-free actual omitted
prime-column fibers whenever their row exceeds the high cutoff.
No abstract disjoint-support map or scalar hypothesis is needed. -/
theorem high_quotient_actual_omissions_zero_free (M B a p j s:ℕ) (A J:Finset ℕ)
    (hB:B≤M) (hBsq:M≤B*B) (hp:p.Prime) (hpow:B<p^j)
    (hj:j≤Nat.log p M) (hs:0<s) (hco:s.Coprime p)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hmax:∀ S⊆Finset.Icc a M,compactGapSafe S a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)
    (hJ:∀ q∈J,0<q∧q.Coprime p∧p^j*(s*q)∈Finset.Icc a M\A):
    ∀ X⊆J,X.Nonempty→(∑ q∈X,(q:ZMod (p^(Nat.log p M-Nat.log p B)))⁻¹) ≠ 0 := by
  classical
  intro X hX hne hzero
  let U:=X.image (fun q=>p^j*(s*q))
  have hU:U⊆Finset.Icc a M\A:=by
    intro d hd
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    exact (hJ q (hX hq)).2.2
  have hUn:U.Nonempty:=hne.image _
  have hdis:Disjoint A U:=Finset.disjoint_left.mpr (fun d hd hu=>(Finset.mem_sdiff.mp (hU hu)).2 hd)
  have hUprops:∀ d∈U,0<d∧d≤M∧p^j∣d:=by
    intro d hd
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    have hh:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp ((hJ q (hX hq)).2.2)).1
    exact ⟨Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hs (hJ q (hX hq)).1),hh.2,dvd_mul_right _ _⟩
  let Q:=p^(Nat.log p M-Nat.log p B)
  let u:=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod Q)*(s:ZMod Q)⁻¹*(p^(Nat.log p M-j):ZMod Q)
  have hqzero:Q∣∑ d∈U,Nat.lcmUpto M/d:=by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    calc
      _=∑ q∈X,((Nat.lcmUpto M/(p^j*(s*q)):ℕ):ZMod Q):=by
        unfold U
        rw [Finset.sum_image]
        intro b hb c hc he
        exact Nat.eq_of_mul_eq_mul_left hs (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he)
      _=∑ q∈X,u*(q:ZMod Q)⁻¹:=by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨h0,hcop,hmem⟩:=hJ q (hX hq)
        exact high_quotient_column_scalar M B p j s q hp hj hB hs h0 hcop hco (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem).1).2
      _=u*(∑ q∈X,(q:ZMod Q)⁻¹):=by rw [Finset.mul_sum]
      _=0:=by rw [hzero,mul_zero]
  have hpassU:=high_quotient_all_other_rows_zero M B p j U hB hBsq hp hpow hUprops hqzero
  have hnew:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A∪U,Nat.lcmUpto M/d:=by
    rw [Finset.sum_union hdis]
    exact dvd_add hpass hpassU
  have hgeo:compactGapSafe (A∪U) a M:=by
    refine ⟨Finset.mem_union_left _ hg.1,Finset.mem_union_left _ hg.2.1,?_⟩
    intro d hd hM
    exact (hg.2.2 d hd hM).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  have hcard:=hmax (A∪U) (Finset.union_subset hA (hU.trans Finset.sdiff_subset)) hgeo hnew
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hpos:=Finset.card_pos.mpr hUn
  omega
#print axioms high_quotient_actual_omissions_zero_free
end Erdos287
