import CompactPengObstructionTransfer
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Chebyshev
open Finset
namespace Erdos287.CompactPole

noncomputable def compactCofactorNumerator (K:ℕ) : ℕ :=
  ∑ j ∈ Icc 1 K, Nat.lcmUpto K / j

theorem compact_cofactor_le_factorial (K:ℕ) :
    compactCofactorNumerator K ≤ K*K.factorial := by
  classical
  have hLf:Nat.lcmUpto K ≤ K.factorial:=Nat.le_of_dvd (Nat.factorial_pos _) (Nat.lcmUpto_dvd_factorial K)
  unfold compactCofactorNumerator
  calc
    _≤∑ j∈Icc 1 K,K.factorial:=sum_le_sum fun j hj=>(Nat.div_le_self _ _).trans hLf
    _=K*K.factorial:=by simp

theorem compact_cofactor_power_bound (K H:ℕ) (hKH:K≤H) (hH:2≤H) :
    K*compactCofactorNumerator K≤H^(H+2) := by
  calc
    _≤K*(K*K.factorial):=Nat.mul_le_mul_left _ (compact_cofactor_le_factorial K)
    _≤K*(K*K^K):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.factorial_le_pow K))
    _=K^(K+2):=by rw [pow_succ,pow_succ];ring
    _≤H^(K+2):=Nat.pow_le_pow_left hKH _
    _≤_:=Nat.pow_le_pow_right (by omega) (by omega)

theorem compact_peng_actual_cofactor_budget (k K H:ℕ) (hk:26≤k) (hKH:K≤H)
    (hH:2≤H) (hheight:H≤2^(3*k^8+1)) :
    K*compactCofactorNumerator K<2^(2^(1024*k^8)) ∧
    10000*H<2^(2^(1024*k^8)) :=
  compact_peng_obstruction_budget k K H compactCofactorNumerator hk hKH hH hheight
    (compact_cofactor_power_bound K H hKH hH)
theorem compact_cofactor_mono : Monotone compactCofactorNumerator := by
  intro K L hKL
  have hdiv : Nat.lcmUpto K ∣ Nat.lcmUpto L := by
    apply Finset.lcm_dvd
    intro j hj
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hKL⟩)
  have hle:=Nat.le_of_dvd (Nat.lcmUpto_pos L) hdiv
  calc
    _≤∑ j∈Icc 1 K,Nat.lcmUpto L/j:=sum_le_sum fun j _=>Nat.div_le_div_right hle
    _≤_:=sum_le_sum_of_subset_of_nonneg
      (fun j hj=>mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hKL⟩)
      (fun _ _ _=>Nat.zero_le _)

theorem compact_peng_actual_prime_budget (k K H M p:ℕ) (hk:26≤k) (hKH:K≤H)
    (hH:2≤H) (hheight:H≤2^(3*k^8+1))
    (hM:2^(2^(1024*k^8))≤M) (hscale:M<K*p) :
    compactCofactorNumerator (M/p)<p :=
  compact_peng_prime_quotient k K H M p compactCofactorNumerator hk hKH hH hheight
    (compact_cofactor_power_bound K H hKH hH) compact_cofactor_mono hM hscale
#print axioms compact_peng_actual_cofactor_budget
#print axioms compact_peng_actual_prime_budget
end Erdos287.CompactPole
