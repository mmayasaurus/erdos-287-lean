import ActualPrimePoleGrid
import PrimeIntervalPool
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- For fixed K, a prime in the top dyadic cofactor interval
eventually exceeds the finite pole budget. Use the already checked
prime half-interval lower count, so no new analytic hypothesis. -/
theorem eventually_complete_reserve_impossible (K:ℕ) (hK:0<K):
    ∃ B:ℕ,∀ M:ℕ,B≤M→∀ a:ℕ,2*a<M→∀ S:Finset ℕ,
      (∀ n∈S,0<n∧n≤M)→(gridMass S).den∣K→
      ∃ n∈Finset.Icc a M,K∣n∧n∉S:=by
  classical
  obtain ⟨B,hB⟩:=eventually_atTop.mp eventually_halfPrimePool_large
  let Q:=max (max B 1) (2*(max K (poleBudget (2*K))+1))
  refine ⟨K*(Q+1),?_⟩
  intro M hM a ha S hS ht
  let H:=M/K
  have hH:Q+1≤H:=(Nat.le_div_iff_mul_le hK).mpr (by simpa [mul_comm] using hM)
  have hBQ:B≤Q:=(le_max_left B 1).trans (le_max_left _ _)
  have hHB:B≤H:=hBQ.trans (by omega)
  have hHpos:0<H:=by omega
  have hcount:=hB H hHB
  have hne:(halfPrimePool H).Nonempty:=by
    by_contra! h
    have he:halfPrimePool H=∅:=h
    rw [he,Finset.card_empty,Nat.cast_zero] at hcount
    have hpos:(0:ℝ)<(H:ℝ)^(1/2:ℝ):=Real.rpow_pos_of_pos (by exact_mod_cast hHpos) _
    linarith
  obtain ⟨p,hp⟩:=hne
  have hprime:=halfPrimePool_prime H p hp
  obtain ⟨hpU,hpL⟩:=Finset.mem_sdiff.mp hp
  have hpH: p≤H:=(Nat.mem_primesLE.mp hpU).1
  have hpHalf:H/2<p:=by
    by_contra! h
    exact hpL (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
  have hpbig:max K (poleBudget (2*K))<p:=by
    have hh:2*(max K (poleBudget (2*K))+1)≤H:= (le_max_right _ _).trans (by omega : Q≤H)
    omega
  have hpK:K<p:=(le_max_left _ _).trans_lt hpbig
  have hpPole:poleBudget (2*K)<p:=(le_max_right _ _).trans_lt hpbig
  have hle:K*p≤M:=by
    have h: p*K≤M:=(Nat.le_div_iff_mul_le hK).mp hpH
    simpa [mul_comm] using h
  have hgt:M<2*(K*p)+K:=by
    have hh:=Nat.mod_add_div M K
    have hr:=Nat.mod_lt M hK
    have h2:H<2*p:=by omega
    have hm:=Nat.mul_le_mul_left K h2.le
    have hstrict:=Nat.mul_lt_mul_of_pos_left h2 hK
    change M<2*(K*p)+K
    dsimp [H] at hstrict
    nlinarith
  -- H/2<p gives H<2p, hence M<K(2p) using quotient bounds.
  have hMlt:M<2*(K*p):=by
    have hh:=Nat.mod_add_div M K
    have hr:=Nat.mod_lt M hK
    have h2:H+1≤2*p:=by omega
    have hm:=Nat.mul_le_mul_left K h2
    dsimp [H] at hm
    nlinarith
  have hlo:a<K*p:=by omega
  have hm:M/p≤2*K:=by
    have hlt:M/p<2*K+1:=(Nat.div_lt_iff_lt_mul hprime.pos).mpr (by nlinarith)
    omega
  refine ⟨K*p,Finset.mem_Icc.mpr ⟨hlo.le,hle⟩,dvd_mul_right _ _,?_⟩
  exact complete_reserve_grid_obstruction S a M K p hprime hK hpK hlo hle hm hpPole hS ht
#print axioms eventually_complete_reserve_impossible
end Erdos287
