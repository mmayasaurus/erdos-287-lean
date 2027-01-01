import CompactParityPackDebt
import DefectMass
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- Combining dense prime blocks with the mass budget for unit
gaps gives a finite obstruction at the lower-mass edge. The prime
supply itself remains a hypothesis. -/
theorem dense_start_mass_obstruction (S:Finset ℕ) (a M h:ℕ)
    (G:Finset ℕ) (p q:ℕ→ℕ) (hh:0<h) (hM:100≤M) (ha:0<a)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hgood:∀ n∈G,(p n).Prime ∧ (q n).Prime ∧
      M<2*p n ∧ M<3*q n ∧ a≤p n ∧ 2*q n≤M ∧
      n≤p n ∧ p n<2*q n ∧ 2*q n≤n+h ∧ (2*q n-p n)%2=1)
    (hmass:2<(∑ i∈Finset.Ico a M,(1:ℚ)/(i+1))+
       (G.card:ℚ)/(h*M:ℕ)):
    gridMass S ≠ 1 := by
  intro hsum
  obtain ⟨k,hcard,hden⟩ := dense_start_prime_debt S a M h G p q hh hM hS hg hgood
  rw [hsum] at hden
  have hden' : (M/3)^k≤1 := by simpa using hden
  have hk : k=0 := by
    by_contra hk
    have hm3 : 2≤M/3 := by omega
    have hk1 : 1≤k := by omega
    have h := Nat.pow_le_pow_right (by omega : 0<M/3) hk1
    rw [pow_one] at h
    omega
  rw [hk,zero_add] at hcard
  have hd : (∑ i∈Finset.Ico a M,(1:ℚ)/(i+1))+
      ((unitDefectSites S a M).card:ℚ)/M ≤ 2 := by
    exact Erdos287.defect_mass_one S (Finset.Ico a M) M (by omega)
      (fun i hi => by have h := Finset.mem_Ico.mp hi; omega)
      (fun i hi => by have h := Finset.mem_Ico.mp hi;exact hg.2.2 i h.1 h.2) hsum
  have hcard' : (G.card:ℚ) ≤ (h:ℚ)*(unitDefectSites S a M).card := by exact_mod_cast hcard
  have hh' : (0:ℚ)<h := by exact_mod_cast hh
  have hM' : (0:ℚ)<M := by exact_mod_cast (show 0<M by omega)
  have hdiv : (G.card:ℚ)/(h*M:ℕ)≤((unitDefectSites S a M).card:ℚ)/M := by
    push_cast
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hM'.le
    exact (div_le_iff₀ hh').mpr (by simpa [mul_comm] using hcard')
  linarith

#print axioms dense_start_mass_obstruction
end Erdos287.CompactPole
