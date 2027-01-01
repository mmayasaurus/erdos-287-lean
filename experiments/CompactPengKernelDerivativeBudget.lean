import Mathlib.Tactic
namespace Erdos287.CompactPole
open scoped Nat

/-- The numerical derivative budget in Peng §4.3 is below the
stated exponential envelope when the inverse scale is at most k³.
This does not assert the analytic derivative or Fourier estimates. -/
theorem kernel_derivative_numeric_budget (k : ℕ) (hk : 1000 ≤ k) :
    let m := 60*k+60
    8 * 2^(4*m) * (m+1)! * (16*(m+1)*k^3)^m ≤ 2^(k^3) := by
  let m := 60*k+60
  have hm : m+1 ≤ k^2 := by dsimp [m]; nlinarith
  have h16 : 16 ≤ k := by omega
  have h16' : 8 ≤ k := by omega
  have hfac := (Nat.factorial_le_pow (m+1)).trans (Nat.pow_le_pow_left hm _)
  have hbase : 16*(m+1)*k^3 ≤ k^6 := by
    calc
      _ ≤ k*(k^2)*k^3 := by gcongr
      _ = _ := by ring
  have htwo : 2^(4*m) ≤ k^m := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num; omega) _
  have he : 1+m+2*(m+1)+6*m ≤ k*k := by dsimp [m]; nlinarith
  have hKaux (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp : 0 < 2^j := by positivity
      rw [pow_succ]
      omega
  have hK := hKaux k
  calc
    _ ≤ k * k^m * (k^2)^(m+1) * (k^6)^m := by gcongr
    _ = k^(1+m+2*(m+1)+6*m) := by
      simp only [pow_mul, pow_add, pow_one]
    _ ≤ k^(k*k) := Nat.pow_le_pow_right (by omega) he
    _ ≤ (2^k)^(k*k) := Nat.pow_le_pow_left hK _
    _ = _ := by rw [←pow_mul]; congr 1; ring

#print axioms kernel_derivative_numeric_budget
end Erdos287.CompactPole
