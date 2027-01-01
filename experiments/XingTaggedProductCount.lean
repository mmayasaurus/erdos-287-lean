import XingCofactorInterval
import XingTaggedQfreeSupply
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Cofactor completion produces odd squarefree q-free numbers inside the
desired interval, not just a broad product band. -/
theorem xing_tagged_product_join (P:Finset ℕ) (r L U q X Z A l t:ℕ) (C:Finset ℕ→Finset ℕ)
    (hq:q.Prime)
    (hP:∀ p∈P,p.Prime∧Odd p∧p≠q∧L≤p∧p≤U)
    (hC:∀ T∈P.powersetCard r,∀ d∈C T,0<d∧d<L∧d≤U∧Odd d∧Squarefree d∧¬q∣d∧
      X≤(∏ p∈T,p)*d∧(∏ p∈T,p)*d≤Z∧l∣A*((∏ p∈T,p)*d)-1∧t∣A*((∏ p∈T,p)*d)+1) :
    ∃ S:Finset ℕ,S.card=∑ T∈P.powersetCard r,(C T).card ∧
       ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z ∧
         (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤U)∧l∣A*n-1∧t∣A*n+1 := by
  classical
  obtain ⟨S,hS,hrep⟩:=xing_cofactor_count P r L C (fun p hp=>⟨(hP p hp).1,(hP p hp).2.2.2.1⟩)
    (fun T hT d hd=>⟨(hC T hT d hd).1,(hC T hT d hd).2.1⟩)
  refine ⟨S,hS,?_⟩
  intro n hn
  obtain ⟨T,hT,d,hd,rfl⟩:=hrep n hn
  have hsub: T⊆P:=(Finset.mem_powersetCard.mp hT).1
  obtain ⟨hd0,hdL,hdU,hdo,hds,hdq,hlo,hhi,hcl,hct⟩:=hC T hT d hd
  have hTp:∀ p∈T,p.Prime:=fun p hp=>(hP p (hsub hp)).1
  have ht0:0<∏ p∈T,p:=Finset.prod_pos fun p hp=>(hTp p hp).pos
  have hto:Odd (∏ p∈T,p):=by
    have ht:∀ p∈T,Odd p:=fun p hp=>(hP p (hsub hp)).2.1
    clear * - ht
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hpt ih =>
      rw [Finset.prod_insert hpt]
      exact (ht p (Finset.mem_insert_self _ _)).mul (ih (fun p hp=>ht p (Finset.mem_insert_of_mem hp)))
  have hnq:¬q∣(∏ p∈T,p)*d:=by
    intro h
    rcases hq.dvd_mul.mp h with h|h
    · have hpos:=hq.factorization_pos_of_dvd ht0.ne' h
      rw [xing_prime_subset_factorization T hTp] at hpos
      by_cases hqT:q∈T
      · exact (hP q (hsub hqT)).2.2.1 rfl
      · simp [hqT] at hpos
    · exact hdq h
  refine ⟨mul_pos ht0 hd0,hto.mul hdo,hnq,hlo,hhi,?_,hcl,hct⟩
  intro p hp hn
  rw [Nat.factorization_mul ht0.ne' hd0.ne',Finsupp.add_apply,xing_prime_subset_factorization T hTp]
  by_cases hpT:p∈T
  · have hp0:d.factorization p=0:=by
      by_contra hh
      exact (not_le_of_gt (hdL.trans_le (hP p (hsub hpT)).2.2.2.1)) (Nat.le_of_dvd hd0 (Nat.dvd_of_factorization_pos hh))
    simp [hpT,hp0,(hP p (hsub hpT)).2.2.2.2]
  · have hpd:p∣d:=by
      rcases hp.dvd_mul.mp hn with h|h
      · have hpos:=hp.factorization_pos_of_dvd ht0.ne' h
        rw [xing_prime_subset_factorization T hTp] at hpos
        simp [hpT] at hpos
      · exact h
    have hfac:d.factorization p≤1:=by
      by_contra! h
      have hh:= (hp.pow_dvd_iff_le_factorization hd0.ne').mpr (show 2≤d.factorization p by omega)
      exact (Nat.squarefree_iff_prime_squarefree.mp hds p hp) (by simpa [pow_two] using hh)
    simpa [hpT] using And.intro hfac ((Nat.le_of_dvd hd0 hpd).trans hdU)

#print axioms xing_tagged_product_join
end Erdos287
