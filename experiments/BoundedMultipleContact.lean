import OneSidedPrimeContact
import ActualSeparateBand
open scoped BigOperators
namespace Erdos287

/-- Distinct successor-prime labels avoid paying capacity on the
short prime-row side. A bounded multiple of an ordinary prime
can be used as the forced omission rather than the prime itself. -/
theorem bounded_multiple_exception_contact (A Q C:Finset ℕ) (a M L U D B:ℕ)
    (q:ℕ→ℕ) (c K E:ℕ) (ha:0<a) (hL:0<L) (hA:A⊆Finset.Icc a M)
    (hg:gapSafe A a M)
    (hQ:∀ p∈Q,p.Prime ∧ L≤p ∧ p≤U ∧ p≤M ∧ M<p*p)
    (hD:0<D)
    (hJ:∀ c∈Finset.Icc ((a+U-1)/U) (M/L),0<c ∧ c∣D)
    (hsize:∑ c∈Finset.Icc ((a+U-1)/U) (M/L),D/c<L^(B+1))
    (hC:∀ p∈C,p.Prime ∧ M<p*p ∧ p≤M ∧ a≤c*p ∧ c*p<M ∧ M/p≤K ∧
      (∑ j∈Finset.Icc 1 K,E/j)<p ∧ q p∈Q ∧ q p∣c*p+1)
    (hE:0<E) (hEd:∀ j∈Finset.Icc 1 K,j∣E)
    (hpass:∀ p∈C∪Q,(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hlarge:((subsetValues (Finset.Icc ((a+U-1)/U) (M/L)) (fun c=>(1:ℚ)/c)).card-1)*B<(C.image q).card) :
    False := by
  classical
  let J:=Finset.Icc ((a+U-1)/U) (M/L)
  let Bad:=possibleBadPrimes Q (numeratorValues J D)
  have hcard:=common_pool_exception_budget J Q D L B hD hJ (fun p hp=>⟨(hQ p hp).1,(hQ p hp).2.1⟩) hsize
  have hn:¬C.image q⊆Bad:=by
    intro h
    have hh:=Finset.card_le_card h
    exact (not_le_of_gt hlarge) (hh.trans hcard)
  obtain ⟨v,hv,hnv⟩:=Finset.not_subset.mp hn
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨hpp,hppow,hpM,hap,hcM,hheight,hsmall,hqQ,hqdiv⟩:=hC p hp
  have hA':∀ n∈A,a≤n ∧ n≤M:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  have hA'':∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (hA' n hn).1,(hA' n hn).2⟩
  letI:Fact p.Prime:=⟨hpp⟩
  have hpool:ordinaryRowCofactors A p⊆Finset.Icc 1 K:=by
    intro j hj
    have hh:=ordinary_row_cofactor_bounds A M p hpp hppow hA'' j hj
    exact Finset.mem_Icc.mpr ⟨by omega,hh.2.1.trans hheight⟩
  have hnotp:c*p∉A:=by
    intro hn
    exact (small_actual_row_omitted A _ M p E hpM hppow hA'' hpool hE hEd hsmall
      (hpass _ (Finset.mem_union_left _ hp)) _ hn) (dvd_mul_left _ _)
  obtain ⟨hqp,hqL,hqU,hqM,hqpow⟩:=hQ (q p) hqQ
  letI:Fact (q p).Prime:=⟨hqp⟩
  have hnotq:c*p+1∉A:=by
    intro hh
    apply hnv
    apply common_pool_retained_exception A J Q M (q p) D hqQ hqM hqpow hA''
      (common_endpoint_cofactors A a M _ L U hqp.pos hL hqL hqU hA') hD
      (fun c hc=>(hJ c hc).2) (hpass _ (Finset.mem_union_right _ hqQ))
    obtain ⟨j,hj⟩:=hqdiv
    exact ⟨j,(ordinary_row_image_mem A (q p) j hqp.pos).mpr (hj ▸ hh)⟩
  exact (hg.2.2 (c*p) hap hcM).elim hnotp hnotq
#print axioms bounded_multiple_exception_contact
end Erdos287
