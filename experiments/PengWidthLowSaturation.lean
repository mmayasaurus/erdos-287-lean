import PengWidthForcedEndpoints
open scoped BigOperators
namespace Erdos287
/-- Every low valuation occurs in a saturated power-width
clique. The high tail contains only the endpoints; losing
even one low color would violate the required size. -/
theorem peng_power_width_low_colors (A:Finset ℕ) (u k:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤2^k)
    (hcard:k+2≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    ∀ c<k,∃ a∈A,(u+a).factorization 2=c := by
  classical
  obtain ⟨ha0,haH,huD⟩:=peng_power_width_forces_endpoints A u k hu hmax hcard hdiv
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
    have h1:f a<k:=(Finset.mem_filter.mp hb).2
    have h2:k≤f a:=(Finset.mem_filter.mp ht).2
    omega)
  have hT:T⊆({0,2^k}:Finset ℕ):=by
    intro a ha
    obtain ⟨haA,hak⟩:=Finset.mem_filter.mp ha
    have hda:2^k∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+a≠0)).mpr hak
    have hda':2^k∣a:=by
      have hh:=Nat.dvd_sub hda huD
      simpa using hh
    have hle:=hmax a haA
    by_cases h:a=0
    · simp [h]
    · have hge:=Nat.le_of_dvd (Nat.pos_of_ne_zero h) hda'
      have he:a=2^k:=by omega
      simp [he]
  have htcard:T.card≤2:=(Finset.card_le_card hT).trans (by exact (Finset.card_insert_le _ _).trans (by simp))
  have hlow:k≤B.card:=by
    rw [←hpart,Finset.card_union_of_disjoint hd] at hcard
    omega
  have hfi:Set.InjOn f B:=by
    intro a ha b hb he
    have haA:a∈A:=(Finset.mem_filter.mp ha).1
    have hbA:b∈A:=(Finset.mem_filter.mp hb).1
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
  have he:B.image f=Finset.range k:=Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range,Finset.card_image_of_injOn hfi];exact hlow)
  intro c hc
  have hmem:c∈B.image f:=he.symm ▸ Finset.mem_range.mpr hc
  obtain ⟨a,ha,hea⟩:=Finset.mem_image.mp hmem
  exact ⟨a,(Finset.mem_filter.mp ha).1,hea⟩
#print axioms peng_power_width_low_colors
end Erdos287
