import PengHighColorAtMostOne
open scoped BigOperators
namespace Erdos287
/-- A translation-independent width bound: all exceptionally high
valuations contribute at most one vertex collectively; lower
valuation classes have both graph and spacing capacities. -/
theorem peng_width_only_color_bound (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r k:ℕ) (hu:0<u) (hmax:∀ a∈A,a≤H) (hH:H<2^k)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤(∑ c∈Finset.range k,min r (H/2^(c+1)+1))+1 := by
  classical
  let f:=fun a:ℕ=>(u+a).factorization 2
  let B:=A.filter (fun a=>f a<k)
  let T:=A.filter (fun a=>k≤f a)
  have hpart:B∪T=A:=by
    ext a
    simp only [B,T,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro ha
      by_cases h:f a<k
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,by omega⟩
  have hd:Disjoint B T:=Finset.disjoint_left.mpr (fun a hb ht=>by
    have h1: f a<k:=(Finset.mem_filter.mp hb).2
    have h2: k≤f a:=(Finset.mem_filter.mp ht).2
    omega)
  have hf:∀ a∈B,f a∈Finset.range k:=by
    intro a ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  have hcolor (c:ℕ):(B.filter (fun a=>f a=c)).card≤min r (H/2^(c+1)+1):=by
    let C:=B.filter (fun a=>f a=c)
    have hCA:C⊆A:=(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    apply le_min
    · apply hcap _ hCA
      intro a ha b hb hne he
      have haA:=hCA ha
      have hbA:=hCA hb
      have heq:(u+a).factorization 2=(u+b).factorization 2:=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      rcases lt_or_gt_of_ne hne with hab|hba
      · exact peng_distinct_dyadic_levels (u+a) (u+b) (by omega) (by omega)
          (by rw [show u+b-(u+a)=b-a by omega];exact hdiv a haA b hbA hab he) heq
      · exact peng_distinct_dyadic_levels (u+b) (u+a) (by omega) (by omega)
          (by rw [show u+a-(u+b)=a-b by omega];exact hdiv b hbA a haA hba (hsym a haA b hbA he)) heq.symm
    · have hs:C⊆A.filter (fun a=>f a=c):=
        fun a ha=>Finset.mem_filter.mpr ⟨hCA ha,(Finset.mem_filter.mp ha).2⟩
      exact (Finset.card_le_card hs).trans (peng_translated_color_count A u H c hu hmax)
  have hB:∑ c∈Finset.range k,(B.filter (fun a=>f a=c)).card=B.card:=by
    simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _=> (1:ℕ)))
  have hlow:B.card≤∑ c∈Finset.range k,min r (H/2^(c+1)+1):=by
    rw [←hB];exact Finset.sum_le_sum (fun c _=>hcolor c)
  have hT:T.card≤1:=peng_high_color_tail_singleton A u H k hu hmax hH
  rw [←hpart,Finset.card_union_of_disjoint hd]
  omega
#print axioms peng_width_only_color_bound
end Erdos287
