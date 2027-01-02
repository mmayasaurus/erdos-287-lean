import CompactPengZeroFinsupp
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The actual zero-prime weighted count has an unconditional error bound
at the reduced scale. The analytic integral comparison is separate. -/
theorem compact_concrete_zero_count_error (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W L R:ℕ) (a:Fin (n+2)→ℕ)
    (hk:10^6≤n+2) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u) (hδ:δ≤1/1000)
    (hW:0<W) (hA:compactSlopeConditions a W) (hLR:L≤R):
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    |compactZeroCount a W L R lam-((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f)|≤N^(3/1000:ℝ):=by
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  have hSF:∀ d∈lam.support,∀ i,Squarefree (d i):=by
    intro d hd
    exact (compact_zero_finsupp_shape n u h δ N W hh hcap hN he d hd).2.2.1
  have hm:=compact_zero_finsupp_mass n u h δ N W hh hcap hN hu h0 h1 hs he hc hδ
  change (∑ d∈lam.support,|lam d|)≤_ at hm
  have ha:0≤∑ d∈lam.support,|lam d|:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hmass:=compact_peng_small_joint_coeff_mass (n+2) N (∑ d∈lam.support,|lam d|) (by omega) hscale ha (by simpa only [show n+2-1=n+1 by omega] using hm)
  exact (compact_zero_count_error a W L R lam hW hA hSF hLR).trans hmass
#print axioms compact_concrete_zero_count_error
end
end Erdos287.CompactPole
