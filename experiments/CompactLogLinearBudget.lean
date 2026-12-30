import CompactAdaptedBudget
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
theorem log_linear_budget (A B:ℕ)
    (hB:16*(A+1)*(Nat.log 2 (A+1)+1)≤B):
    A*Nat.log 2 B≤B := by
  let l:=Nat.log 2 (A+1)
  let m:=Nat.log 2 (l+1)
  let e:=l+m+4
  have hl:2^l≤A+1:=Nat.pow_log_le_self _ (by omega)
  have hm:2^m≤l+1:=Nat.pow_log_le_self _ (by omega)
  have hl':A+1<2^l*2:=by
    simpa [pow_succ] using Nat.lt_pow_succ_log_self (by decide:1<2) (A+1)
  have hm':l+1<2^m*2:=by
    simpa [pow_succ] using Nat.lt_pow_succ_log_self (by decide:1<2) (l+1)
  have hml:m≤l:=by
    dsimp [m]
    have hh:=Nat.log_lt_of_lt_pow (show l+1≠0 by omega)
      (show l+1<2^(l+1) from Nat.lt_pow_self (by decide))
    omega
  have heq:2^e=16*2^l*2^m:=by dsimp [e];rw [pow_add,pow_add];ring
  have hJ:2^e≤B:=by
    rw [heq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hl) hm).trans hB
  have hlow:A*e≤2^e:=by
    have h1:A≤2*2^l:=by omega
    have h2:e≤4*(l+1):=by dsimp [e];omega
    have h3:l+1≤2*2^m:=by omega
    have hh:=Nat.mul_le_mul h1 (h2.trans (Nat.mul_le_mul_left 4 h3))
    rw [heq]
    nlinarith only [hh]
  have hs:∀ k:ℕ,e≤k→A*k≤2^k:=by
    intro k hk
    induction k with
    | zero=>dsimp [e] at hk;omega
    | succ k ih=>
      by_cases h:e≤k
      · have h4:=ih h
        have hk':1≤k:=by dsimp [e] at h;omega
        have h5:A≤A*k:=by simpa using Nat.mul_le_mul_left A hk'
        rw [pow_succ,Nat.mul_add,Nat.mul_one]
        omega
      · have h':k+1=e:=by omega
        rw [h'];exact hlow
  have he: e≤Nat.log 2 B:=Nat.le_log_of_pow_le (by decide:1<2) hJ
  have hpos:0<2^e:=pow_pos (by decide) _
  exact (hs _ he).trans (Nat.pow_log_le_self _ (by omega))
#print axioms log_linear_budget
end Erdos287.FreeLayerLift
