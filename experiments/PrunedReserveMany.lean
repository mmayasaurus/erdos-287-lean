import EventuallyPrunedReserve
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- At sufficiently large scale for fixed K, not just one but at
least sqrt(floor(M/K)) distinct K-multiples must be absent from
every baseline on the terminal 1/K grid. -/
theorem eventually_pruned_reserve_many (K:ℕ) (hK:0<K):
    ∃ B:ℕ,∀ M:ℕ,B≤M→∀ a:ℕ,2*a<M→∀ S:Finset ℕ,
      (∀ n∈S,0<n∧n≤M)→(gridMass S).den∣K→
      ((M/K:ℕ):ℝ)^(1/2:ℝ)≤
        (((Finset.Icc a M).filter (fun n=>K∣n∧n∉S)).card:ℝ):=by
  classical
  obtain ⟨B,hB⟩:=eventually_atTop.mp eventually_halfPrimePool_large
  let Q:=max (max B 1) (2*(max K (poleBudget (2*K))+1))
  refine ⟨K*(Q+1),?_⟩
  intro M hM a ha S hS ht
  let H:=M/K
  have hH:Q+1≤H:=(Nat.le_div_iff_mul_le hK).mpr (by simpa [mul_comm] using hM)
  have hBQ:B≤Q:=(le_max_left B 1).trans (le_max_left _ _)
  have hHB:B≤H:=hBQ.trans (by omega)
  have hcount:=hB H hHB
  have hsub:(halfPrimePool H).image (fun p=>K*p)⊆
      (Finset.Icc a M).filter (fun n=>K∣n∧n∉S):=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    have hprime:=halfPrimePool_prime H p hp
    obtain ⟨hpU,hpL⟩:=Finset.mem_sdiff.mp hp
    have hpH:p≤H:=(Nat.mem_primesLE.mp hpU).1
    have hpHalf:H/2<p:=by
      by_contra! h
      exact hpL (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
    have hpbig:max K (poleBudget (2*K))<p:=by
      have hh:2*(max K (poleBudget (2*K))+1)≤H:= (le_max_right _ _).trans (by omega : Q≤H)
      omega
    have hpK:K<p:=(le_max_left _ _).trans_lt hpbig
    have hpPole:poleBudget (2*K)<p:=(le_max_right _ _).trans_lt hpbig
    have hle:K*p≤M:=by
      have h:p*K≤M:=(Nat.le_div_iff_mul_le hK).mp hpH
      simpa [mul_comm] using h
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
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.le,hle⟩,dvd_mul_right _ _,
      complete_reserve_grid_obstruction S a M K p hprime hK hpK hlo hle hm hpPole hS ht⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_left hK h)] at hc
  exact hcount.trans (by exact_mod_cast hc)
#print axioms eventually_pruned_reserve_many
end Erdos287
