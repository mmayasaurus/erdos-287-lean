import PrunedReserveMany
import HaloChainEndpointMass
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- Forced missing K-multiples are isolated if K≥4. Each carries
two distinct neighboring selected sites (when they are interior).
This combines the prime-pole obstruction with exact halo counting. -/
theorem multiple_halo_double (O S:Finset ℕ) (a b K:ℕ)
    (ha:0<a) (hK:4≤K)
    (hO:∀ n∈O,a<n∧n<b∧n∉S)
    (hdiv:∀ n∈O,K∣n) (hg:gapSafe S a b):
    2*O.card≤S.card:=by
  have hstart:haloStarts O=O:=by
    apply Finset.filter_true_of_mem
    intro n hn
    intro hn'
    have h1:=hdiv n hn
    have h2:=hdiv (n-2) hn'
    have hpos:2≤n:=by have :=hO n hn;omega
    have h3:K∣2:=by
      have hh:=Nat.dvd_sub h1 h2
      rwa [show n-(n-2)=2 by omega] at hh
    have hh:=Nat.le_of_dvd (by decide : 0<2) h3
    omega
  have h:=halo_start_count_lower O S a b ha hg hO
  rw [hstart] at h
  omega

/-- The fixed-K top prime pool is in fact interior except
possibly one endpoint. Taking even K≥4 forces a growing halo. -/
theorem eventually_terminal_grid_halo_count (K:ℕ) (hK:4≤K):
    ∃ B:ℕ,∀ M:ℕ,B≤M→∀ a:ℕ,0<a→2*a<M→∀ S:Finset ℕ,
      (∀ n∈S,0<n∧n≤M)→(gridMass S).den∣K→gapSafe S a M→
      2*((M/K:ℕ):ℝ)^(1/2:ℝ)≤(S.card:ℝ):=by
  obtain ⟨B,hB⟩:=eventually_pruned_reserve_many K (by omega)
  refine ⟨B,?_⟩
  intro M hM a ha ham S hS ht hg
  let O:Finset ℕ:=(Finset.Icc a M).filter (fun n=>K∣n∧n∉S)
  have hO:∀ n∈O,a<n∧n<M∧n∉S:=by
    intro n hn
    obtain ⟨hI,hdiv,hnS⟩:=Finset.mem_filter.mp hn
    obtain ⟨hl,hh⟩:=Finset.mem_Icc.mp hI
    have hna:n≠a:=fun he=>hnS (he ▸ hg.1)
    have hnb:n≠M:=fun he=>hnS (he ▸ hg.2.1)
    exact ⟨by omega,by omega,hnS⟩
  have hdiv:∀ n∈O,K∣n:=fun n hn=>(Finset.mem_filter.mp hn).2.1
  have hc:=multiple_halo_double O S a M K ha hK hO hdiv hg
  have hh:=hB M hM a ham S hS ht
  change ((M/K:ℕ):ℝ)^(1/2:ℝ)≤(O.card:ℝ) at hh
  have hc':2*(O.card:ℝ)≤(S.card:ℝ):=by exact_mod_cast hc
  linarith

#print axioms multiple_halo_double
#print axioms eventually_terminal_grid_halo_count
end Erdos287
