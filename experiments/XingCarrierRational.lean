import XingOddLCM
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The integer energy representation gives exactly the rational distance energy. -/
theorem xing_energy_normalize (S:Finset ℕ) (Q:ℕ) (h:ℤ)
    (hQ:0<Q) (hS:∀ n∈S,0<n ∧ n∣Q) :
    ((∑ n∈S,(2*(xingDist h n).toNat)^2*(Q/n)^2 : ℕ):ℚ) =
      (Q:ℚ)^2 * ∑ n∈S, ((2:ℚ)*(xingDist h n).toNat/n)^2 := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn0,hd⟩:=hS n hn
  have he : ((Q/n:ℕ):ℚ)=(Q:ℚ)/n := by
    apply (eq_div_iff (by exact_mod_cast hn0.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel hd
  rw [he]
  ring

/-- The scale-independent inequality in normalized rational units. -/
theorem xing_energy_rational_bound
    (S D:Finset ℕ) (Q K A R H:ℕ) (h:ℤ) (hQ:0<Q)
    (hS:∀ n∈S,0<n∧n∣Q)
    (hb:A*K*Q^2≤R*(D.card*Q^2+H^2*(∑ n∈S\D,(2*(xingDist h n).toNat)^2*(Q/n)^2))) :
    (A:ℚ)*K≤R*(D.card+ (H:ℚ)^2*∑ n∈S\D,((2:ℚ)*(xingDist h n).toNat/n)^2) := by
  have he:=xing_energy_normalize (S\D) Q h hQ (fun n hn=>hS n (Finset.mem_sdiff.mp hn).1)
  have hc : (A:ℚ)*K*(Q:ℚ)^2≤R*(D.card*(Q:ℚ)^2+(H:ℚ)^2*((∑ n∈S\D,(2*(xingDist h n).toNat)^2*(Q/n)^2 : ℕ):ℚ)) := by exact_mod_cast hb
  rw [he] at hc
  have heq : (R:ℚ)*(D.card*(Q:ℚ)^2+(H:ℚ)^2*((Q:ℚ)^2*∑ n∈S\D,((2:ℚ)*(xingDist h n).toNat/n)^2)) =
    (R*(D.card+(H:ℚ)^2*∑ n∈S\D,((2:ℚ)*(xingDist h n).toNat/n)^2))*(Q:ℚ)^2 := by ring
  rw [heq] at hc
  exact le_of_mul_le_mul_right hc (by positivity)

#print axioms xing_energy_normalize
#print axioms xing_energy_rational_bound
end Erdos287
