import WeightedContactBarrier
open scoped BigOperators
namespace Erdos287

/-- Translation modulo P is injective on a full period. -/
theorem phase_map_injective (P x : ℕ) (hP:0<P) :
    Set.InjOn (fun t:ℕ=>(x+t)%P) ↑(Finset.range P) := by
  intro a ha b hb h
  change (x+a)%P=(x+b)%P at h
  have ha' : a<P := Finset.mem_range.mp ha
  have hb' : b<P := Finset.mem_range.mp hb
  have h1:=Nat.mod_add_div (x+a) P
  have h2:=Nat.mod_add_div (x+b) P
  let c:=(x+a)/P
  let d:=(x+b)/P
  change (x+a)%P+P*c=x+a at h1
  change (x+b)%P+P*d=x+b at h2
  have hc:c=d:=by
    by_contra hh
    rcases lt_or_gt_of_ne hh with hl|hl
    · have he:=Nat.mul_le_mul_left P (show c+1≤d by omega)
      rw [Nat.mul_add,mul_one] at he
      omega
    · have he:=Nat.mul_le_mul_left P (show d+1≤c by omega)
      rw [Nat.mul_add,mul_one] at he
      omega
  rw [hc] at h1
  omega

theorem phase_map_surj (P x : ℕ) (hP:0<P) :
    (Finset.range P).image (fun t=>(x+t)%P)=Finset.range P := by
  have hsub:(Finset.range P).image (fun t=>(x+t)%P)⊆Finset.range P:=by
    intro y hy
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ hP)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injOn (phase_map_injective P x hP)]

/-- Every coordinate is retained in exactly d cyclic phases. -/
theorem periodic_phase_count (P d x : ℕ) (hP:0<P) (hd:d≤P) :
    (∑ t∈Finset.range P,(if (x+t)%P<d then 1 else 0:ℚ))=d := by
  let f : ℕ→ℚ :=fun y=>if y<d then 1 else 0
  have he: (∑ y∈(Finset.range P).image (fun t=>(x+t)%P),f y)=
      ∑ t∈Finset.range P,f ((x+t)%P) := by
    rw [Finset.sum_image (phase_map_injective P x hP)]
  rw [phase_map_surj P x hP] at he
  change (∑ t∈Finset.range P,f ((x+t)%P))=d
  rw [←he]
  unfold f
  rw [←Finset.sum_filter]
  have hfilter:(Finset.range P).filter (fun y=>y<d)=Finset.range d:=by
    ext y
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hfilter]
  simp

/-- There exists an independent weighted strip at the exact
fraction d/P of the total, even for arbitrary uneven coordinates. -/
theorem weighted_contact_strip {I:Type*} [DecidableEq I]
    (J:Finset I) (P d:ℕ) (w:I→ℚ) (x:I→ℕ)
    (hP:0<P) (hd:0<d) (hDP:d≤P) :
    ∃ t<P,(d:ℚ)*(∑ i∈J,w i)≤
      (P:ℚ)*(∑ i∈J.filter (fun i=>(x i+t)%P<d),w i) ∧
      ∀ i∈J.filter (fun i=>(x i+t)%P<d),
        ∀ j∈J.filter (fun i=>(x i+t)%P<d),x i≤x j→
          x j-x i<d∨P-d<x j-x i := by
  let mask (t:ℕ) (i:I):Bool:=decide ((x i+t)%P<d)
  have hc:∀ i∈J,∑ t∈Finset.range P,(if mask t i then 1 else 0:ℚ)=d:=by
    intro i hi
    simpa [mask] using periodic_phase_count P d (x i) hP hDP
  obtain ⟨t,ht,hm⟩:=weighted_phase_average J P d w mask hP hc
  refine ⟨t,ht,?_,?_⟩
  · simpa [mask,Finset.sum_filter] using hm
  · intro i hi j hj hxy
    exact periodic_strip_distance P d (x i) (x j) t hd hDP hxy
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

#print axioms periodic_phase_count
#print axioms weighted_contact_strip
end Erdos287
