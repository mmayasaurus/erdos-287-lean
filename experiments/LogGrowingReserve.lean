import GrowingPoleBudget
import PrimeIntervalPool
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- A fully explicit sufficient scale inequality, with K allowed
to grow, guarantees all top-band prime multiples are missing.
The only prime input is a nonempty half-prime pool. -/
theorem growing_reserve_top_pool (S:Finset ℕ) (a M K:ℕ)
    (hK:0<K) (ha:2*a<M)
    (hsize:4*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ))≤((M/K:ℕ):ℝ))
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:(gridMass S).den∣K):
    (halfPrimePool (M/K)).image (fun p=>K*p)⊆
      (Finset.Icc a M).filter (fun n=>K∣n∧n∉S):=by
  classical
  intro n hn
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
  have hprime:=halfPrimePool_prime (M/K) p hp
  obtain ⟨hpU,hpL⟩:=Finset.mem_sdiff.mp hp
  have hpH:p≤M/K:=(Nat.mem_primesLE.mp hpU).1
  have hpHalf:(M/K)/2<p:=by
    by_contra! h
    exact hpL (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
  have h2:M/K<2*p:=by omega
  have hq:((M/K:ℕ):ℝ)<2*p:=by exact_mod_cast h2
  have hpSize:2*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ))<(p:ℝ):=by linarith
  have hle:K*p≤M:=by
    have h:p*K≤M:=(Nat.le_div_iff_mul_le hK).mp hpH
    simpa [mul_comm] using h
  have hlt:M<2*(K*p):=by
    have hh:=Nat.mod_add_div M K
    have hr:=Nat.mod_lt M hK
    have h2':M/K+1≤2*p:=by omega
    have hm:=Nat.mul_le_mul_left K h2'
    nlinarith
  have hnot:=quantitative_pruned_reserve S a M K p hK hprime ha hlt hle hpSize hS hgrid
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hle⟩,dvd_mul_right _ _,hnot⟩

theorem growing_reserve_pruning_count (S:Finset ℕ) (a M K:ℕ)
    (hK:0<K) (ha:2*a<M)
    (hsize:4*(K:ℝ)*Real.exp ((Real.log 4+4)*(2*K:ℕ))≤((M/K:ℕ):ℝ))
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:(gridMass S).den∣K):
    (halfPrimePool (M/K)).card≤
      ((Finset.Icc a M).filter (fun n=>K∣n∧n∉S)).card:=by
  have hc:=Finset.card_le_card (growing_reserve_top_pool S a M K hK ha hsize hS hgrid)
  rwa [Finset.card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_left hK h)] at hc
#print axioms growing_reserve_top_pool
#print axioms growing_reserve_pruning_count
end Erdos287
