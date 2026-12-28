import WideBandReciprocalMass
open Filter
open scoped Topology
namespace Erdos287
/-- For any fixed desired saving, some fixed polynomial prime
band makes integers avoiding it arbitrarily sparse, uniformly
in the removed row prime and the cofactor height. -/
theorem eventual_wide_band_avoidance (R:ℕ) (hR:0<R):
    ∃ t:ℕ,6≤t ∧ ∀ᶠ n:ℕ in atTop,∀ H p:ℕ,4*n^t≤H→
      (R:ℝ)*(((Finset.Icc 1 H).filter (fun d=>∀ q∈wideBandPrimes n t p,¬q∣d)).card:ℝ)≤H := by
  obtain ⟨t,ht,hmean⟩:=eventual_wide_band_mean (2*R)
  refine ⟨t,ht,?_⟩
  filter_upwards [hmean,eventually_ge_atTop (64:ℕ)] with n hn hn64
  intro H p hH
  let P:=wideBandPrimes n t p
  have hp:=fun q hq=>((wide_band_geometry n t p hn64).2.2 q hq).1
  have hsub:P⊆Finset.Icc 1 (2*n^t):=by
    intro q hq
    have hh:=(wide_band_geometry n t p hn64).2.2 q hq
    exact Finset.mem_Icc.mpr ⟨hh.1.pos,hh.2.2⟩
  have hc:P.card≤2*n^t:=by
    have hh:=Finset.card_le_card hsub
    simpa [Nat.card_Icc] using hh
  have hm:(2*(R:ℝ))≤primeReciprocalMean P:=by exact_mod_cast hn p
  have hm0:0<primeReciprocalMean P:=lt_of_lt_of_le (by positivity) hm
  have havoid:=prime_avoidance_upper H P hp hm0
  have hC:2*(P.card:ℝ)≤H:=by exact_mod_cast (show 2*P.card≤H by nlinarith)
  have hmul:=mul_le_mul_of_nonneg_right hm (show 0≤(((Finset.Icc 1 H).filter (fun d=>∀ q∈P,¬q∣d)).card:ℝ) by positivity)
  change (R:ℝ)*(((Finset.Icc 1 H).filter (fun d=>∀ q∈P,¬q∣d)).card:ℝ)≤H
  linarith
#print axioms eventual_wide_band_avoidance
end Erdos287
