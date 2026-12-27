import LocalSignedGrid
import SparseCofactorNeutral
open scoped BigOperators
namespace Erdos287

/-- A changed set of cofactors bounded by H cannot contain a
single high prime-power carrier if its signed reciprocal mass vanishes. -/
theorem high_cofactor_power_fixed (C:Finset ℕ) (pos:ℕ→Bool)
    (H r e n:ℕ) (hr:r.Prime) (he:0<e)
    (hC:∀ c∈C,0<c ∧ c≤H) (htop:H<2*r^e)
    (hn:n∈C) (hd:r^e∣n) (hz:signedGridMass C pos=0) : False := by
  have hu : ∀ m∈C,m≠n→¬r^e∣m := by
    intro m hm hne hmd
    obtain ⟨i,hi⟩:=hd
    obtain ⟨j,hj⟩:=hmd
    have hi0 : 0 < i := by
      have h : 0 < n := (hC n hn).1
      by_contra! h0
      have hz0 : i=0 := by omega
      simp [hi,hz0] at h
    have hj0 : 0 < j := by
      have h : 0 < m := (hC m hm).1
      by_contra! h0
      have hz0 : j=0 := by omega
      simp [hj,hz0] at h
    have hi1:i=1 := by
      by_contra h
      have hi2 : 2 ≤ i := by omega
      have hh:=Nat.mul_le_mul_left (r^e) hi2
      have hnle: n≤H := (hC n hn).2
      rw [hi] at hnle
      omega
    have hj1:j=1 := by
      by_contra h
      have hj2 : 2 ≤ j := by omega
      have hh:=Nat.mul_le_mul_left (r^e) hj2
      have hmle:m≤H := (hC m hm).2
      rw [hj] at hmle
      omega
    exact hne (by simp [hi,hj,hi1,hj1])
  have hsurv:=signed_unique_power_survives C pos n r e hr he hn (fun c hc=>(hC c hc).1) hd hu
  rw [hz] at hsurv
  norm_num at hsurv
  have hr2 : r ≤ r^e := by
    simpa using (Nat.pow_le_pow_right hr.pos (show 1≤e by omega))
  have hq:=hr.two_le
  omega

/-- Exact signed exchange in a p-row preserves every sufficiently
large prime-power cofactor carrier, irrespective of exchange size. -/
theorem high_row_power_fixed (C:Finset ℕ) (pos:ℕ→Bool)
    (p H r e n:ℕ) (hp:0<p) (hr:r.Prime) (he:0<e)
    (hC:∀ c∈C,0<c ∧ c≤H) (htop:H<2*r^e)
    (hn:n∈C) (hd:r^e∣n)
    (hz:(∑ c∈C, if pos c then (1:ℚ)/(p*c:ℕ) else -(1:ℚ)/(p*c:ℕ))=0) : False := by
  have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  apply high_cofactor_power_fixed C pos H r e n hr he hC htop hn hd
  have hmass : signedGridMass C pos = (p:ℚ)*(∑ c∈C, if pos c then (1:ℚ)/(p*c:ℕ) else -(1:ℚ)/(p*c:ℕ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    have hcq:(c:ℚ)≠0 := by exact_mod_cast (hC c hc).1.ne'
    split <;> push_cast <;> field_simp
  rw [hmass,hz,mul_zero]

#print axioms high_cofactor_power_fixed
#print axioms high_row_power_fixed
end Erdos287

namespace Erdos287
/-- A high-cofactor carrier cannot change in a sparse modular-neutral
exchange. Such a change therefore requires the stated minimum
numerator budget, independently of any adjacency geometry. -/
theorem high_carrier_modular_complexity (C:Finset ℕ) (pos:ℕ→Bool)
    (p H r e n:ℕ) (hp:0<p) (hr:r.Prime) (he:0<e)
    (hC:∀ c∈C,0<c ∧ c≤H) (htop:H<2*r^e)
    (hn:n∈C) (hd:r^e∣n)
    (hdiv:(p:ℤ)∣∑ c∈C,(if pos c then (1:ℤ) else -1)*((∏ d∈C,d)/c:ℕ)) :
    p≤C.card*H^(C.card-1) := by
  by_contra! hsmall
  let sgn : ℕ→ℤ := fun c=>if pos c then 1 else -1
  have hs : ∀ c∈C,|sgn c|≤1 := by
    intro c hc
    simp only [sgn]
    split <;> norm_num
  have hz:=sparse_cofactor_mass_neutral C H p sgn hp hC hs hdiv hsmall
  apply high_row_power_fixed C pos p H r e n hp hr he hC htop hn hd
  rw [←hz]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [sgn]
  split <;> simp
#print axioms high_carrier_modular_complexity
end Erdos287
