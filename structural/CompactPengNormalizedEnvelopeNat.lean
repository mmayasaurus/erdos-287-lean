import CompactPengKernelDerivativeBudget
import Mathlib.Tactic
open scoped Nat
set_option maxHeartbeats 1000000
namespace Erdos287.CompactPole

/-- The alternative finite-order cutoff has R=2(m+1), and its
slightly different Fourier envelope is still below 2^(k³). -/
theorem kernel_normalized_envelope_nat (k:ℕ) (hk:2000≤k) :
    let m:=60*k+60
    96*16^m*m ! *(1+(18*(m+1)+2)*k^3)^m≤2^(k^3) := by
  let m:=60*k+60
  have hm:m+1≤k^2:=by dsimp [m];nlinarith
  have h18:18≤k:=by omega
  have hA:18*(m+1)+2≤k^3:=by
    have he:=Nat.mul_le_mul h18 hm
    nlinarith [show 18*(m+1)≤18*k^2 by gcongr,show k^2≥2 by nlinarith,
      Nat.mul_le_mul_right (k^2) (show 19≤k by omega)]
  have hbase:1+(18*(m+1)+2)*k^3≤k^7:=by
    have he:=Nat.mul_le_mul_right (k^3) hA
    have hk7 : k^6+1≤k^7:=by
      rw [pow_succ]
      have hP:1≤k^6:=Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.mul_le_mul_left (k^6) (show 2≤k by omega)]
    exact (by nlinarith [he] : 1+(18*(m+1)+2)*k^3≤k^6+1).trans hk7
  have hfac := (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (show m≤k^2 by omega) _)
  have he:1+m+2*m+7*m≤k*k:=by dsimp [m];nlinarith
  have hKaux (j:ℕ):j≤2^j:=by
    induction j with
    | zero=>simp
    | succ j ih =>
      have hp:0<2^j:=by positivity
      rw [pow_succ]
      omega
  have hK:=hKaux k
  calc
    _ ≤ k * k^m * (k^2)^m * (k^7)^m := by gcongr <;> omega
    _ = k^(1+m+2*m+7*m) := by simp only [pow_mul,pow_add,pow_one]
    _ ≤ k^(k*k) := Nat.pow_le_pow_right (by omega) he
    _ ≤ (2^k)^(k*k) := Nat.pow_le_pow_left hK _
    _ = _ := by rw [←pow_mul]; congr 1; ring

#print axioms kernel_normalized_envelope_nat
end Erdos287.CompactPole
