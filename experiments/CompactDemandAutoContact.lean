import CompactDemandAutoGrid
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shortRow (p a b:ℕ):Finset ℕ:=(Finset.Icc a b).filter (fun d=>p∣d) |>.image (fun d=>d/p)

/-- A positive interval whose upper endpoint is below p² automatically
has a short-prime zero-sum cofactor row in any sum-one selection. -/
theorem short_interval_zero (p a b:ℕ) [Fact p.Prime] (S:Finset ℕ)
    (ha:0 < a) (hb:b < p^2) (hS:S⊆Finset.Icc a b)
    (h:(∑ d∈S,(1:ℚ)/d)=1):
    ∃ T⊆shortRow p a b, (∀ i∈shortRow p a b,p*i∈S→i∈T) ∧
      p∣∑ i∈T,shortInverse p i := by
  have hpos:∀ d∈S,0 < d:=fun d hd=>ha.trans_le (Finset.mem_Icc.mp (hS hd)).1
  have hbound:∀ d∈S,d < p^2:=fun d hd=>(Finset.mem_Icc.mp (hS hd)).2.trans_lt hb
  have hgrid:=short_grid_properties p S hpos hbound
  have hw:=short_grid_weights p S hpos hbound
  apply short_prime_row_zero p (shortGrid p S) S (shortRow p a b) (shortInverse p)
    hgrid.1 hgrid.2 hpos (fun d hd=>(hw d hd).1) (fun d hd=>(hw d hd).2) _ h
  unfold shortRow
  apply Finset.image_subset_image
  intro d hd
  obtain ⟨hdS,hdp⟩:=Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hS hdS,hdp⟩

theorem short_row_bounds (p a b:ℕ) [Fact p.Prime] (ha:0 < a) :
    ∀ i∈shortRow p a b,0 < i ∧ i≤b/p ∧ a≤p*i ∧ p*i≤b := by
  classical
  intro i hi
  obtain ⟨d,hd,hdi⟩:=Finset.mem_image.mp hi
  obtain ⟨hdI,hdp⟩:=Finset.mem_filter.mp hd
  obtain ⟨had,hdb⟩:=Finset.mem_Icc.mp hdI
  have he:p*i=d:=by rw [←hdi,Nat.mul_comm,Nat.div_mul_cancel hdp]
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at he
    omega
  · rw [←hdi]
    exact Nat.div_le_div_right hdb
  · simpa [he] using had
  · simpa [he] using hdb

/-- The reflection rank obstruction applies to actual gap-two selections
with no externally supplied arithmetic grid. -/
theorem short_interval_contact_rank (p a b k:ℕ) [Fact p.Prime] (S D:Finset ℕ)
    (neighbor:ℕ→ℕ)
    (ha:0 < a) (hb:b < p^2) (hS:S⊆Finset.Icc a b)
    (h:(∑ d∈S,(1:ℚ)/d)=1)
    (hK0:0 < b/p) (hp:2*(b/p) < p) (hk:0 < k)
    (hD:D⊆shortRow p a b)
    (hbad:¬∃ T⊆shortRow p a b,D⊆T ∧ p∣∑ i∈T,shortInverse p i)
    (hn:∀ i∈D,(p*i+1=neighbor i ∨ neighbor i+1=p*i) ∧
      a≤neighbor i ∧ neighbor i≤b)
    (hg:∀ d,a≤d→d < b→d∈S∨d+1∈S):
    ∃ C⊆D,(∃ i∈C,neighbor i∈S) ∧
      (2*C.card-2^((shortRow p a b).card-C.card))^k
        ≤(2*(2*(6*(b/p)/(Nat.sqrt (p/(b/p))))+1))^k*
          ((k+1)^(k*2^k)*(25*(b/p)*p)) := by
  have hpos:∀ d∈S,0 < d:=fun d hd=>ha.trans_le (Finset.mem_Icc.mp (hS hd)).1
  have hbound:∀ d∈S,d < p^2:=fun d hd=>(Finset.mem_Icc.mp (hS hd)).2.trans_lt hb
  have hgrid:=short_grid_properties p S hpos hbound
  have hw:=short_grid_weights p S hpos hbound
  apply short_prime_row_contact_rank p (b/p) k (shortGrid p S) S (shortRow p a b) D (shortInverse p) neighbor
    hK0 hp (fun i hi=>⟨(short_row_bounds p a b ha i (hD hi)).1,(short_row_bounds p a b ha i (hD hi)).2.1⟩)
    hk hD hbad (fun i hi=>ZMod.natCast_zmod_val _) hgrid.1 hgrid.2 hpos (fun d hd=>(hw d hd).1)
    (fun d hd=>(hw d hd).2) _ h
  · intro i hi
    obtain ⟨h1|h1,hnA,hnB⟩:=hn i hi
    · have hh:=hg (p*i) (short_row_bounds p a b ha i (hD hi)).2.2.1 (by omega)
      simpa [h1] using hh
    · have hh:=hg (neighbor i) hnA (by have := (short_row_bounds p a b ha i (hD hi)).2.2.2; omega)
      rw [h1] at hh
      exact hh.symm
  · unfold shortRow
    apply Finset.image_subset_image
    intro d hd
    obtain ⟨hdS,hdp⟩:=Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hS hdS,hdp⟩

#print axioms short_interval_zero
#print axioms short_row_bounds
#print axioms short_interval_contact_rank
end Erdos287
