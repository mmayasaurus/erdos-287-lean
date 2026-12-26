import OrdinaryPrimeRowTransfer
open scoped BigOperators
namespace Erdos287
/-- Two actual masks passing a common modulus have peeled ordinary
    high-row differences of arbitrarily small relative support.
    Proper-power groups are counted whole, not split into strata. -/
theorem actual_passing_mask_peeled_sparsity (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M B K:ℕ,0<M→B=Nat.log 2 M→B0≤B→
      ∀ (T S P A A':Finset ℕ),
      (∀ p∈T,p.Prime ∧ p≤M ∧ M<p*p ∧ 2^(B/(48*Q+2))≤M/p ∧ p∣K)→
      (∀ p∈S,p.Prime ∧ p≤M ∧ M/p<2^(B/(48*Q+2)))→
      (∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M)→
      (∀ d∈P,M^11<d^20)→
      (∀ n∈A,0<n ∧ n≤M)→(∀ n∈A',0<n ∧ n≤M)→
      (∑ n∈A,Nat.lcmUpto M/n)%K=(∑ n∈A',Nat.lcmUpto M/n)%K→
      ∃ J N:ℕ→Finset ℕ,
      (∀ p∈T,J p⊆ordinaryRowCofactors (A'\A) p ∧ N p⊆ordinaryRowCofactors (A\A') p ∧
        (∑ j∈ordinaryRowCofactors (A'\A) p\J p,(j:ZMod p)⁻¹)=0 ∧
        (∑ j∈ordinaryRowCofactors (A\A') p\N p,(j:ZMod p)⁻¹)=0 ∧
        (∑ j∈J p,(j:ZMod p)⁻¹)=(∑ j∈N p,(j:ZMod p)⁻¹)) ∧
      ∀ F:Finset ℕ,
        F⊆(T.biUnion (fun p=>(J p∪N p).image (fun j=>p*j))) ∪
        (S.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))) ∪
        (P.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))) →
        (Q:ℝ)*(F.card:ℝ)≤4*M := by
  obtain ⟨B0,h⟩ := actual_peeled_sparsity Q hQ
  refine ⟨B0,?_⟩
  intro M B K hM hB hB0 T S P A A' hT hS hP hp hA hA' hpass
  apply h M B hM hB hB0 T S P
    (fun p=>ordinaryRowCofactors (A'\A) p)
    (fun p=>ordinaryRowCofactors (A\A') p)
    (fun p hp=>⟨(hT p hp).1,(hT p hp).2.1,(hT p hp).2.2.1,(hT p hp).2.2.2.1⟩)
    hS hP hp
  · intro p hp
    exact ordinary_row_cofactor_bounds (A'\A) M p (hT p hp).1 (hT p hp).2.2.1
      (fun n hn=>hA' n (Finset.mem_sdiff.mp hn).1)
  · intro p hp
    exact ordinary_row_cofactor_bounds (A\A') M p (hT p hp).1 (hT p hp).2.2.1
      (fun n hn=>hA n (Finset.mem_sdiff.mp hn).1)
  · intro p hp
    letI : Fact p.Prime := ⟨(hT p hp).1⟩
    exact ordinary_row_signed_transfer A A' M p K
      (hT p hp).2.1 (hT p hp).2.2.1 (hT p hp).2.2.2.2 hA hA' hpass
#print axioms actual_passing_mask_peeled_sparsity
end Erdos287
