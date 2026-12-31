import CompactDemandSingleton
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem short_interval_selected_row_zero (p a b:ℕ) [Fact p.Prime] (S:Finset ℕ)
    (ha:0 < a) (hb:b < p^2) (hS:S⊆Finset.Icc a b)
    (h:(∑ d∈S,(1:ℚ)/d)=1):
    p∣∑ i∈(shortRow p a b).filter (fun i=>p*i∈S),shortInverse p i := by
  classical
  have hpos:∀ d∈S,0 < d:=fun d hd=>ha.trans_le (Finset.mem_Icc.mp (hS hd)).1
  have hbound:∀ d∈S,d < p^2:=fun d hd=>(Finset.mem_Icc.mp (hS hd)).2.trans_lt hb
  have hgrid:=short_grid_properties p S hpos hbound
  have hw:=short_grid_weights p S hpos hbound
  have hR:((S.filter (fun d=>p∣d)).image (fun d=>d/p))⊆shortRow p a b:=by
    unfold shortRow
    apply Finset.image_subset_image
    intro d hd
    obtain ⟨hdS,hdp⟩:=Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hS hdS,hdp⟩
  have hEq:(shortRow p a b).filter (fun i=>p*i∈S)=(S.filter (fun d=>p∣d)).image (fun d=>d/p):=by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,his⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_image.mpr ⟨p*i,Finset.mem_filter.mpr ⟨his,dvd_mul_right p i⟩,Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos⟩
    · intro hi
      refine Finset.mem_filter.mpr ⟨hR hi,?_⟩
      obtain ⟨d,hd,he⟩:=Finset.mem_image.mp hi
      obtain ⟨hdS,hdp⟩:=Finset.mem_filter.mp hd
      rw [←he,Nat.mul_comm,Nat.div_mul_cancel hdp]
      exact hdS
  -- Reuse normalized grid cancellation on S, keeping the actual row.
  let L:=shortGrid p S
  have hPL:0 < p*L:=Nat.mul_pos (Fact.out : p.Prime).pos hgrid.1
  have hsum:(∑ d∈S,(p*L)/d)=p*L:=by
    have he:(∑ d∈S,(1:ℚ)/d)=((∑ d∈S,(p*L)/d:ℕ):ℚ)/(p*L:ℕ):=by
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hh:(((p*L)/d:ℕ):ℚ)*(d:ℚ)=(p*L:ℕ):=by exact_mod_cast Nat.div_mul_cancel (hw d hd).1
      rw [←show ((p*L:ℕ):ℚ)=(p:ℚ)*(L:ℚ) by push_cast; rfl]
      apply (div_eq_div_iff (show (d:ℚ)≠0 by exact_mod_cast (hpos d hd).ne') (show ((p*L:ℕ):ℚ)≠0 by exact_mod_cast hPL.ne')).mpr
      simpa [mul_comm] using hh.symm
    rw [h] at he
    have hq:((∑ d∈S,(p*L)/d:ℕ):ℚ)=(p*L:ℕ):=by
      have hh:=(eq_div_iff (show ((p*L:ℕ):ℚ)≠0 by exact_mod_cast hPL.ne')).mp he
      linarith
    exact_mod_cast hq
  have hz:p∣∑ d∈S,if p∣d then shortInverse p (d/p) else 0:=
    (supported_grid_dvd_iff S p L _ hgrid.2 (fun d hd=>(hw d hd).2)).mp (by rw [hsum];exact dvd_mul_right p L)
  rw [←Finset.sum_filter] at hz
  rw [hEq,Finset.sum_image]
  · exact hz
  · intro d hd e he hde
    have h1:=Nat.div_mul_cancel (Finset.mem_filter.mp hd).2
    have h2:=Nat.div_mul_cancel (Finset.mem_filter.mp he).2
    simpa [h1,h2] using congrArg (fun x:ℕ=>x*p) hde

/-- General row elimination with both demanded and forbidden sites. -/
theorem short_interval_forbidden_clause (p a b:ℕ) [Fact p.Prime] (S D E:Finset ℕ)
    (ha:0 < a) (hb:b < p^2) (hS:S⊆Finset.Icc a b)
    (h:(∑ d∈S,(1:ℚ)/d)=1)
    (hD:D⊆shortRow p a b) (hE:E⊆shortRow p a b)
    (hd:∀ i∈D,p*i∈S) (he:∀ i∈E,p*i∉S)
    (hbad:¬∃ T⊆shortRow p a b,D⊆T ∧ Disjoint T E ∧ p∣∑ i∈T,shortInverse p i):
    False := by
  classical
  let T:=(shortRow p a b).filter (fun i=>p*i∈S)
  apply hbad
  refine ⟨T,Finset.filter_subset _ _,?_,?_,short_interval_selected_row_zero p a b S ha hb hS h⟩
  · exact fun i hi=>Finset.mem_filter.mpr ⟨hD hi,hd i hi⟩
  · exact Finset.disjoint_left.mpr (fun i hi hEi=>he i hEi (Finset.mem_filter.mp hi).2)

#print axioms short_interval_selected_row_zero
#print axioms short_interval_forbidden_clause
end Erdos287
