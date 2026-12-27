import BaseWitnessEnergyBridge
open scoped BigOperators
namespace Erdos287
/-- A finite residue supply for every retained base-digit family
can be transferred directly to a nonmissing modular target, if all
nonzero frequencies satisfy the corresponding distance and window
separation hypotheses. This does not assert the analytic supply. -/
theorem all_frequency_lcm_target (p:ℕ) [NeZero p]
    (B U:Finset ℕ) (C:ZMod p→ℕ→Finset ℕ)
    (l r:ZMod p→ℕ) (K:ℕ) (w:ℕ→ZMod p) (c E:ℝ)
    (hK:0<K) (hc:0≤c)
    (hC:∀ t≠0,∀ n∈B,(C t n).Nonempty)
    (hsub:∀ t≠0,∀ n∈B,C t n⊆U)
    (hb:∀ t≠0,∀ n∈B,∀ d∈C t n,n∣d)
    (hw:∀ t≠0,∀ n∈B,r t-l t<n)
    (hQ:∀ t≠0,∀ n∈B,p∣(C t n).lcm id)
    (hno:∀ t≠0,∀ v,l t≤v→v≤r t→¬p∣v)
    (hmul:∀ t≠0,∀ d∈U,(B.filter (fun n=>d∈C t n)).card≤K)
    (henergy:∀ t≠0,∀ d∈U,(∀ v∈Finset.Icc (l t) (r t),¬d∣v)→c≤(((t*w d).valMinAbs:ℝ)/p)^2)
    (hE:E≤(B.card:ℝ)*c/K)
    (hgap:(p-1:ℕ)*((2:ℝ)^U.card*Real.exp (-2*E))<(2:ℝ)^U.card):
    ∀ v:ZMod p,∃ S⊆U,∑ d∈S,w d=v := by
  intro v
  by_contra! hn
  obtain ⟨t,ht,hbad⟩:=missing_target_low_energy p U w v E hn hgap
  have hgood:=base_witness_energy_bridge B U (C t) p (l t) (r t) K
    (fun d=>((t*w d).valMinAbs:ℝ)/p) c hK hc (hC t ht) (hsub t ht) (hb t ht)
    (hw t ht) (hQ t ht) (hno t ht) (hmul t ht) (henergy t ht)
  exact (not_lt_of_ge (hE.trans hgood)) hbad
#print axioms all_frequency_lcm_target
end Erdos287

