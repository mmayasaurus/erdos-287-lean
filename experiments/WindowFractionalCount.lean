import WindowFractionalTransfer
open scoped BigOperators
namespace Erdos287

theorem integral_window_sum (w : ℕ→ℚ) (i k n : ℕ) (hn : i+k≤n) :
    (∑ j∈Finset.range n,w j*integralWindowCoeff i k j)=windowMass w k i := by
  have he : (Finset.range n).filter (fun j=>i≤j ∧ j < i+k)=
      (Finset.range k).image (fun j=>i+j) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨h,hi,hk⟩
      exact ⟨j-i,by omega,by omega⟩
    · rintro ⟨t,ht,rfl⟩
      omega
  unfold integralWindowCoeff
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter,he,Finset.sum_image]
  · rfl
  · intro x hx y hy hxy
    change i+x=i+y at hxy
    omega

theorem fixed_window_fractional_count (i k n : ℕ) (hk : 0<k)
    (hn : i+k+1≤n) (lam : ℚ) :
    (∑ j∈Finset.range n,windowCoeff i k lam j)=k := by
  have h1 := integral_window_sum (fun _=>1) i k n (by omega)
  have h2 := integral_window_sum (fun _=>1) (i+1) k n (by omega)
  simp [windowMass] at h1 h2
  simp_rw [window_coeff_mix i k _ hk lam]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,h1,h2]
  ring

theorem fixed_window_fractional_mass (w : ℕ→ℚ) (i k n : ℕ) (hk : 0<k)
    (hn : i+k+1≤n) (lam : ℚ) :
    (∑ j∈Finset.range n,w j*windowCoeff i k lam j)=
    lam*windowMass w k i+(1-lam)*windowMass w k (i+1) := by
  simp only [window_coeff_mix i k _ hk lam]
  simp_rw [mul_add,←mul_assoc,mul_comm (w _) lam,mul_comm (w _) (1-lam),mul_assoc]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    integral_window_sum w i k n (by omega),integral_window_sum w (i+1) k n (by omega)]

#print axioms fixed_window_fractional_count
#print axioms fixed_window_fractional_mass
end Erdos287
