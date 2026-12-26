import SeparateBandContact
open scoped BigOperators
namespace Erdos287

/-- The two adjacent carriers may lie in different prime bands,
each with its own common endpoint pool and exact numerator grid. -/
theorem actual_separate_band (A P Q C:Finset ℕ) (a M L U T V D E B F K H:ℕ)
    (l r:ℕ→ℕ) (ha:0<a) (hL:0<L) (hT:0<T) (hA:A⊆Finset.Icc a M)
    (hg:gapSafe A a M)
    (hP:∀ p∈P,p.Prime ∧ L≤p ∧ p≤U ∧ p≤M ∧ M<p*p)
    (hQ:∀ q∈Q,q.Prime ∧ T≤q ∧ q≤V ∧ q≤M ∧ M<q*q)
    (hD:0<D) (hE:0<E)
    (hJ:∀ c∈Finset.Icc ((a+U-1)/U) (M/L),0<c ∧ c∣D)
    (hV:∀ c∈Finset.Icc ((a+V-1)/V) (M/T),0<c ∧ c∣E)
    (hsize:∑ c∈Finset.Icc ((a+U-1)/U) (M/L),D/c<L^(B+1))
    (hsize₂:∑ c∈Finset.Icc ((a+V-1)/V) (M/T),E/c<T^(F+1))
    (hC:∀ d∈C,a≤d ∧ d<M ∧ l d∈P ∧ r d∈Q ∧ l d∣d ∧ r d∣d+1)
    (hl:∀ p∈P,(C.filter (fun i=>l i=p)).card≤K)
    (hr:∀ q∈Q,(C.filter (fun i=>r i=q)).card≤H)
    (hlarge:K*((subsetValues (Finset.Icc ((a+U-1)/U) (M/L)) (fun c=>(1:ℚ)/c)).card-1)*B+
      H*((subsetValues (Finset.Icc ((a+V-1)/V) (M/T)) (fun c=>(1:ℚ)/c)).card-1)*F<C.card)
    (hpass:∀ p∈P∪Q,(∑ n∈A,Nat.lcmUpto M/n)%p=0) : False := by
  obtain ⟨d,hd,hexl,hexr⟩:=separate_band_pool_contact _ _ P Q C D E L T B F K H l r hD hE hJ hV
    (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1⟩) (fun q hq=>⟨(hQ q hq).1,(hQ q hq).2.1⟩) hsize hsize₂ hl hr hlarge
  obtain ⟨had,hdM,hlP,hrQ,hld,hrd⟩:=hC d hd
  obtain ⟨hpl,hLl,hUl,hlM,hlh⟩:=hP (l d) hlP
  obtain ⟨hqr,hTr,hVr,hrM,hrh⟩:=hQ (r d) hrQ
  have hA':∀ n∈A,a≤n ∧ n≤M:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  letI:Fact (Nat.Prime (l d)):=⟨hpl⟩
  have hnotl:d∉A:=by
    intro h
    apply hexl
    apply common_pool_retained_exception A _ P M (l d) D hlP hlM hlh
       (fun n hn=>⟨ha.trans_le (hA' n hn).1,(hA' n hn).2⟩)
       (common_endpoint_cofactors A a M _ L U hpl.pos hL hLl hUl hA') hD
       (fun c hc=>(hJ c hc).2) (hpass _ (Finset.mem_union_left _ hlP))
    obtain ⟨j,hj⟩:=hld
    exact ⟨j,(ordinary_row_image_mem A (l d) j hpl.pos).mpr (hj ▸ h)⟩
  letI:Fact (Nat.Prime (r d)):=⟨hqr⟩
  have hnotr:d+1∉A:=by
    intro h
    apply hexr
    apply common_pool_retained_exception A _ Q M (r d) E hrQ hrM hrh
       (fun n hn=>⟨ha.trans_le (hA' n hn).1,(hA' n hn).2⟩)
       (common_endpoint_cofactors A a M _ T V hqr.pos hT hTr hVr hA') hE
       (fun c hc=>(hV c hc).2) (hpass _ (Finset.mem_union_right _ hrQ))
    obtain ⟨j,hj⟩:=hrd
    exact ⟨j,(ordinary_row_image_mem A (r d) j hqr.pos).mpr (hj ▸ h)⟩
  exact (hg.2.2 d had hdM).elim hnotl hnotr
#print axioms actual_separate_band
end Erdos287
