import ConsecutiveReciprocalReserve
open scoped BigOperators
namespace Erdos287

/-- Consecutive weights 10..19 on an even common grid give 26
consecutive exact five-deletion masses at every positive dilation.
No claim that this grid equals a complementary LCM. -/
theorem scaled_seed_fixture (t:ℕ) (ht:0<t) (n:ℕ) (hn:60≤n) (hn':n≤85) :
    ∃ V⊆Finset.Icc (t*24504479) (t*46558512+1),
      gapSafe V (t*24504479) (t*46558512+1) ∧
      (∑ i∈V,(1:ℚ)/i)=
        (∑ i∈(Finset.Icc (t*24504479) (t*46558512+1):Finset ℕ),(1:ℚ)/i)-(n:ℚ)/(t*465585120) := by
  have hdiv:∀ i<10,10+i∣t*465585120 := by
    intro i hi
    interval_cases i <;> exact dvd_mul_of_dvd_right (by decide) _
  have hsite:∀ i<10,t*24504479<t*465585120/(10+i) ∧
      t*465585120/(10+i)<t*46558512+1 ∧ (t*465585120/(10+i))%2=0 := by
    intro i hi
    interval_cases i <;> norm_num at *
    all_goals
      rw [Nat.mul_div_assoc _ (by decide)]
      constructor
      · exact Nat.mul_lt_mul_of_pos_left (by decide) ht
      · constructor
        · apply Nat.mul_le_mul_left
          decide
        · apply Nat.mod_eq_zero_of_dvd
          exact dvd_mul_of_dvd_right (by decide) _
  simpa [Nat.cast_mul] using scaled_reciprocal_reserve 10 10 5 (t*465585120) (t*24504479) (t*46558512+1)
    (by decide) (by positivity) (by decide) hdiv hsite (by nlinarith) n (by simpa using hn) (by simpa using hn')
#print axioms scaled_seed_fixture
end Erdos287
