import FrozenQuantumSum
open scoped BigOperators
/-- Mapping each free denominator to its complementary divisor turns
the exact reciprocal sum into a subset sum of distinct integers
in a short quotient interval. -/
theorem free_complement_map (S : Finset ℕ) (B a b : ℕ)
    (hB : 0<B) (ha : 0<a)
    (hS : ∀ n∈S,a≤n ∧ n≤b ∧ n∣B) :
    ∃ Q : Finset ℕ,Q.card=S.card ∧
      (∀ q∈Q,0<q ∧ B/b≤q ∧ q≤B/a ∧ q∣B) ∧
      (∑ n∈S,(1:ℚ)/n)*(B:ℚ)=((∑ q∈Q,q:ℕ):ℚ) := by
  classical
  let Q := S.image (fun n=>B/n)
  have hmap : Set.InjOn (fun n : ℕ=>B/n) (↑S:Set ℕ) := by
    intro n hn t ht he
    have hn' : n∈S := hn
    have ht' : t∈S := ht
    have h1 := Nat.div_mul_cancel (hS n hn').2.2
    have h2 := Nat.div_mul_cancel (hS t ht').2.2
    have hp : 0<B/n := by
      apply Nat.div_pos
      · exact Nat.le_of_dvd hB (hS n hn').2.2
      · exact ha.trans_le (hS n hn').1
    change B/n=B/t at he
    rw [←he] at h2
    exact Nat.eq_of_mul_eq_mul_left hp (h1.trans h2.symm)
  have hQc : Q.card=S.card := Finset.card_image_of_injOn hmap
  have hmass := free_sum_grid S B hB (fun n hn=>⟨ha.trans_le (hS n hn).1,(hS n hn).2.2⟩)
  refine ⟨Q,hQc,?_,?_⟩
  · intro q hq
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨han,hnb,hnd⟩ := hS n hn
    exact ⟨Nat.div_pos (Nat.le_of_dvd hB hnd) (ha.trans_le han),
      Nat.div_le_div_left hnb (ha.trans_le han),Nat.div_le_div_left han ha,
      Nat.div_dvd_of_dvd hnd⟩
  · rw [hmass]
    unfold Q
    rw [Finset.sum_image (fun a ha b hb he=>hmap ha hb he)]
#print axioms free_complement_map
