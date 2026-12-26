import HighPrimeDisjoint
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- For distinct coprime high moduli, the total heights of all
    complete rows cannot exceed the largest denominator. -/
theorem actual_high_height_sum (rows:Finset ℕ) (M:ℕ)
    (hp:∀ p∈rows,0<p) (hh:∀ p∈rows,M<p*p)
    (hc:∀ p∈rows,∀ q∈rows,p≠q→p.Coprime q) :
    ∑ p∈rows,M/p≤M := by
  classical
  let S := fun p:ℕ=>(Finset.Icc 1 (M/p)).image (fun j=>p*j)
  have hcard : ∀ p∈rows,(S p).card=M/p := by
    intro p hr
    dsimp [S]
    rw [Finset.card_image_of_injective _ (fun a b hab=>Nat.eq_of_mul_eq_mul_left (hp p hr) hab)]
    simp [Nat.card_Icc]
  have hsub : rows.biUnion S⊆Finset.Icc 1 M := by
    intro n hn
    obtain ⟨p,hpr,hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hj0,hjM⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by nlinarith [hp p hpr],by
      have h := Nat.mul_le_mul_left p hjM
      exact h.trans (Nat.mul_div_le M p)⟩
  have hd : (rows:Set ℕ).PairwiseDisjoint S := by
    intro p hpr q hqr hpq
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hn
    obtain ⟨k,hk,he'⟩ := Finset.mem_image.mp hn'
    have hnS : n∈rows.biUnion S := Finset.mem_biUnion.mpr ⟨p,hpr,hn⟩
    have hnM := Finset.mem_Icc.mp (hsub hnS)
    have hpqD : p*q∣n := (hc p hpr q hqr hpq).mul_dvd_of_dvd_of_dvd
      ⟨j,he.symm⟩ ⟨k,he'.symm⟩
    have hle := (Nat.le_of_dvd (by omega : 0<n) hpqD).trans hnM.2
    rcases le_total p q with h|h
    · have hh' := Nat.mul_le_mul_left p h
      have hht := hh p hpr
      omega
    · have hh' := Nat.mul_le_mul_right q h
      have hht := hh q hqr
      omega
  calc
    _=∑ p∈rows,(S p).card := Finset.sum_congr rfl (fun p hp=> (hcard p hp).symm)
    _=(rows.biUnion S).card := (Finset.card_biUnion hd).symm
    _≤(Finset.Icc 1 M).card := Finset.card_le_card hsub
    _=M := by simp [Nat.card_Icc]
#print axioms actual_high_height_sum
end Erdos287
