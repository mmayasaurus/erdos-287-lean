module
public import CutPersistence
public import CellDivisorSpan
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Crossing a carrier of the level must have an active prefix cut
on at least one side, even for levels below the maximal valuation. -/
theorem carrier_has_active_cut (A : List ℕ) (d p e : ℕ)
    (hp : p.Prime) (hd : 0<d) (hq : p^e ∣ d) :
    p^e ∣ (unitSum A).den ∨ p^e ∣ (unitSum (A++[d])).den := by
  have hs : unitSum (A++[d])-unitSum A=(1:Rat)/(d:Rat) := by
    rw [unitSum_append]
    simp [unitSum]
  have hden : ((1:Rat)/(d:Rat)).den=d := by
    rw [one_div,Rat.inv_natCast_den_of_pos hd]
  have hD := Rat.sub_den_dvd_lcm (unitSum (A++[d])) (unitSum A)
  rw [hs,hden] at hD
  have hv := (hp.pow_dvd_iff_le_factorization
    (Nat.lcm_ne_zero (unitSum (A++[d])).den_nz (unitSum A).den_nz)).mp
    (dvd_trans hq hD)
  rw [Nat.factorization_lcm (unitSum (A++[d])).den_nz (unitSum A).den_nz] at hv
  change e≤max ((unitSum (A++[d])).den.factorization p) ((unitSum A).den.factorization p) at hv
  rcases le_max_iff.mp hv with h|h
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization (unitSum (A++[d])).den_nz).mpr h)
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization (unitSum A).den_nz).mpr h)

/-- Active arcs between successive carriers cover every carrier.
Their count is at least half the carrier count, rounded up. -/
theorem active_arc_count (N : ℕ) (S : Finset ℕ)
    (hc : ∀ i < N, i ∈ S ∨ ∃ j ∈ S, i=j+1) :
    (N+1)/2 ≤ S.card := by
  have hsub : Finset.range N ⊆ S ∪ S.image (fun j=>j+1) := by
    intro i hi
    rcases hc i (Finset.mem_range.mp hi) with h|⟨j,hj,rfl⟩
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le S (S.image (fun j=>j+1))
  have h3 : (S.image (fun j=>j+1)).card ≤ S.card := Finset.card_image_le
  simp only [Finset.card_range] at h1
  omega

/-- Each active arc costs at least ceil(q/2) prefix cuts.
This is the cut-lifetime budget, independent of the number of carriers. -/
theorem active_arc_budget (N q : ℕ) (S : Finset ℕ) (width : ℕ→ℕ)
    (hc : ∀ i < N, i ∈ S ∨ ∃ j ∈ S, i=j+1)
    (hw : ∀ j ∈ S, (q+1)/2 ≤ width j) :
    ((N+1)/2)*((q+1)/2) ≤ ∑ j∈S,width j := by
  calc
    _ ≤ S.card*((q+1)/2) := Nat.mul_le_mul_right _ (active_arc_count N S hc)
    _ = ∑ _j∈S, (q+1)/2 := by simp
    _ ≤ _ := Finset.sum_le_sum hw

/-- For distinct carrier endpoints, any intervening section with
steps at most two spans at least ceil(q/2) steps. -/
theorem carrier_arc_min_steps (a b q n : ℕ)
    (hab : a<b) (ha : q∣a) (hb : q∣b) (hspan : b-a≤2*n) :
    (q+1)/2≤n := by
  have h := common_divisor_le_span a b q (2*n) hab hspan ha hb
  omega

/-- Activity propagates to both ends of a carrier-free band.
At the next carrier, at least one of those adjacent bands must
be active, with no assumption of maximal valuation. -/
theorem carrier_band_cover (A L R : List ℕ) (d p e : ℕ)
    (hp : p.Prime) (he : 0<e) (hd : 0<d) (hq : p^e∣d)
    (hL : ∀ x∈L,0<x) (hR : ∀ x∈R,0<x)
    (hnL : ∀ x∈L,¬p^e∣x) (hnR : ∀ x∈R,¬p^e∣x) :
    p^e∣(unitSum A).den ∨ p^e∣(unitSum ((A++L++[d])++R)).den := by
  rcases carrier_has_active_cut (A++L) d p e hp hd hq with h|h
  · exact Or.inl ((prime_row_aggregate_equiv p e A L hp he hL hnL).mp h)
  · exact Or.inr (prefix_level_persists (A++L++[d]) R p e hp he hR hnR h)

#print axioms carrier_arc_min_steps
#print axioms carrier_band_cover
#print axioms carrier_has_active_cut
#print axioms active_arc_count
#print axioms active_arc_budget
end Erdos287
