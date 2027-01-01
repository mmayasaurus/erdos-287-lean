import PengWidthCliqueTight
open scoped BigOperators
namespace Erdos287
/-- At the minimal candidate width 2^k for k+2 labels,
the count forces one member in every low valuation class,
and two members in the high tail. If one class were missing,
the cardinality would be too small. -/
theorem peng_power_width_high_tail (A:Finset ℕ) (u k:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤2^k)
    (hcard:k+2≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    2≤(A.filter (fun a=>k≤(u+a).factorization 2)).card := by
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
  have hfi:Set.InjOn f B:=by
    intro a ha b hb he
    have haA: a∈A:=(Finset.mem_filter.mp ha).1
    have hbA: b∈A:=(Finset.mem_filter.mp hb).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab|hba
    · exact peng_distinct_dyadic_levels (u+a) (u+b) (by omega) (by omega)
        (by rw [show u+b-(u+a)=b-a by omega];exact hdiv a haA b hbA hab) he
    · exact peng_distinct_dyadic_levels (u+b) (u+a) (by omega) (by omega)
        (by rw [show u+a-(u+b)=a-b by omega];exact hdiv b hbA a haA hba) he.symm
  have hsub:B.image f⊆Finset.range k:=by
    intro n hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hfi,Finset.card_range] at hc
  rw [←hpart,Finset.card_union_of_disjoint hd] at hcard
  change 2≤T.card
  omega
#print axioms peng_power_width_high_tail
end Erdos287
