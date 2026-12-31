import XingCarrierCount
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Exact integer energy scaling from a count of large phases. Each denominator
is a divisor of Q, so Q/n is the integer scaling factor. -/
theorem xing_count_energy
    (S D:Finset ℕ) (Q H:ℕ) (h:ℤ) (hdiv:∀ n∈S,0<n∧n∣Q):
    (S.filter fun n=>n∉D ∧ n≤2*H*(xingDist h n).toNat).card*Q^2
      ≤H^2*(∑ n∈S\D,(2*(xingDist h n).toNat)^2*(Q/n)^2) := by
  classical
  let T:=S.filter fun n=>n∉D ∧ n≤2*H*(xingDist h n).toNat
  have ht:T⊆S\D:=by
    intro n hn
    obtain ⟨hs,hd,_⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_sdiff.mpr ⟨hs,hd⟩
  have hlocal:∀ n∈T,Q^2≤H^2*((2*(xingDist h n).toNat)^2*(Q/n)^2):=by
    intro n hn
    obtain ⟨hs,_,hle⟩:=Finset.mem_filter.mp hn
    have he:n*(Q/n)=Q:=Nat.mul_div_cancel' (hdiv n hs).2
    have hb:=Nat.mul_le_mul_right (Q/n) hle
    rw [he] at hb
    calc
      Q^2≤(2*H*(xingDist h n).toNat*(Q/n))^2:=Nat.pow_le_pow_left hb 2
      _=H^2*((2*(xingDist h n).toNat)^2*(Q/n)^2):=by ring
  calc
    _=∑ n∈T,Q^2:=by simp [T]
    _≤∑ n∈T,H^2*((2*(xingDist h n).toNat)^2*(Q/n)^2):=Finset.sum_le_sum hlocal
    _≤∑ n∈S\D,H^2*((2*(xingDist h n).toNat)^2*(Q/n)^2):=Finset.sum_le_sum_of_subset ht
    _=_:=by rw [Finset.mul_sum]

#print axioms xing_count_energy
end Erdos287
