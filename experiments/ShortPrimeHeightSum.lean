import PrimeDyadicCounting
import Mathlib.Data.Nat.Log
open scoped BigOperators
namespace Erdos287
/-- The short rows with primes in a restricted dyadic exponent range
    have total height bounded by the number of bands divided by
    the least exponent. -/
theorem short_prime_height_sum (P:Finset ℕ) (M L B:ℕ)
    (hP:∀ p∈P,p.Prime ∧ L≤Nat.log 2 p ∧ Nat.log 2 p≤B)
    (hc:∀ b∈Finset.Icc L B,((Nat.primesLE (2^(b+1))).card:ℝ)≤
      6*(2:ℝ)^(b+1)/(b+1:ℝ)) :
    ∑ p∈P,((M/p:ℕ):ℝ)≤((B+1-L:ℕ):ℝ)*12*M/(L+1:ℝ) := by
  classical
  let rows := Finset.Icc L B
  let band := fun b=>P.filter (fun p=>Nat.log 2 p=b)
  have hcov : P⊆rows.biUnion band := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨Nat.log 2 p,Finset.mem_Icc.mpr (hP p hp).2,
      Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hd : (rows:Set ℕ).PairwiseDisjoint band := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro p hp hpc
    exact hbc ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hpc).2)
  have hbound : ∀ b∈rows,∀ p∈band b,2^b≤p := by
    intro b hb p hp
    obtain ⟨hpm,he⟩ := Finset.mem_filter.mp hp
    rw [←he]
    exact Nat.pow_log_le_self 2 (hP p hpm).1.ne_zero
  have hcount : ∀ b∈rows,((band b).card:ℝ)≤6*(2:ℝ)^(b+1)/(b+1:ℝ) := by
    intro b hb
    have hs : band b⊆Nat.primesLE (2^(b+1)) := by
      intro p hp
      obtain ⟨hpm,he⟩ := Finset.mem_filter.mp hp
      have hlt := Nat.lt_pow_succ_log_self (by decide:1<2) p
      rw [he] at hlt
      exact Nat.mem_primesLE.mpr ⟨hlt.le,(hP p hpm).1⟩
    exact (by exact_mod_cast Finset.card_le_card hs : ((band b).card:ℝ)≤
      (Nat.primesLE (2^(b+1))).card).trans (hc b hb)
  have h := dyadic_short_budget P rows band M L 6 (by norm_num) hcov hd
    (fun b hb=>(Finset.mem_Icc.mp hb).1) hbound hcount
  have he : rows.card=B+1-L := by simp [rows,Nat.card_Icc]
  rw [he] at h
  convert h using 1 <;> ring
#print axioms short_prime_height_sum
end Erdos287
