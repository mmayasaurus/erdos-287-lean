import CompactPengCommonWeight
import CompactPengSingleSharedCount
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
theorem compact_single_log_count_eq (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W L R:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (a:Fin (n+2)→ℕ) (i:Fin (n+2)) (ha:0<a i) (hNL:N≤L):
    compactLogPrimeCount a W L R i (compactSingleFinsupp n u h δ N W hh hcap hN he i)=
    compactLogPrimeCount a W L R i (compactZeroFinsupp n u h δ N W hh hcap hN he):=by
  unfold compactLogPrimeCount
  apply Finset.sum_congr rfl
  intro r hr
  split_ifs with hp
  · have hsize: N≤(a i*r+1:ℕ):=by
      apply hNL.trans
      exact_mod_cast (show L≤a i*r+1 by
        have hL:= (Finset.mem_Ioc.mp hr).1.le
        have h1:1≤a i:=ha
        have hr':r≤a i*r:=by simpa using Nat.mul_le_mul_right r h1
        omega)
    rw [compact_single_weight_eq_on_prime n u h δ N W hh hcap hN he a i r hp.2 hsize]
  · rfl
theorem compact_single_count_relative (Z S I L:ℝ) (hZ:0<Z) (hI:0<I) (hL:0<L) 
    (h:|Z*S-L*I|≤(2/1000000:ℝ)*L*I):
    0<S∧|S-L*I/Z|≤(2/1000000:ℝ)*(L*I/Z):=by
  have hR:0<L*I/Z:=by positivity
  have he:Z*(S-L*I/Z)=Z*S-L*I:=by field_simp
  rw [←he,abs_mul,abs_of_pos hZ] at h
  have h':|S-L*I/Z|≤(2/1000000:ℝ)*(L*I/Z):=by
    have hp:|S-L*I/Z|≤((2/1000000:ℝ)*L*I)/Z:=(le_div_iff₀ hZ).2 (by linarith only [h])
    convert hp using 1 <;> ring
  exact ⟨by linarith [(abs_le.mp h').1],h'⟩
#print axioms compact_single_log_count_eq
#print axioms compact_single_count_relative
end
end Erdos287.CompactPole
