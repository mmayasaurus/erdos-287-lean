import BaseFamilyWitnessCount
import MinorArcSurvival
open scoped BigOperators
namespace Erdos287
/-- Real energy version of the base-count bound. Every distinct
nondividing carrier has an explicitly assumed lower bound on its
distance energy, and the multiplicity loss is charged only once. -/
theorem base_witness_energy_bridge (B U:Finset ℕ) (C:ℕ→Finset ℕ)
    (Q l r K:ℕ) (x:ℕ→ℝ) (c:ℝ)
    (hKpos:0<K) (hc:0≤c)
    (hC:∀ n∈B,(C n).Nonempty)
    (hsub:∀ n∈B,C n⊆U)
    (hb:∀ n∈B,∀ d∈C n,n∣d)
    (hwidth:∀ n∈B,r-l<n)
    (hQ:∀ n∈B,Q∣(C n).lcm id)
    (hno:∀ v,l≤v→v≤r→¬Q∣v)
    (hK:∀ d∈U,(B.filter (fun n=>d∈C n)).card≤K)
    (henergy:∀ d∈U,(∀ v∈Finset.Icc l r,¬d∣v)→c≤(x d)^2):
    (B.card:ℝ)*c/(K:ℝ)≤∑ j∈U,(x j)^2 := by
  classical
  let W:=U.filter (fun d=>∀ v∈Finset.Icc l r,¬d∣v)
  have hh:=base_family_witness_count B U C Q l r K hC hsub hb hwidth hQ hno hK
  have hR:(B.card:ℝ)≤(W.card:ℝ)*K:=by exact_mod_cast hh
  have hp:0<(K:ℝ):=by exact_mod_cast hKpos
  have hmul:(B.card:ℝ)/(K:ℝ)≤W.card:=(div_le_iff₀ hp).mpr hR
  calc
    _=(B.card:ℝ)/(K:ℝ)*c:=by ring
    _≤(W.card:ℝ)*c:=mul_le_mul_of_nonneg_right hmul hc
    _=∑ _j∈W,c:=by simp
    _≤∑ j∈W,(x j)^2:=Finset.sum_le_sum (fun j hj=>henergy j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U) (fun j _ _=>sq_nonneg _)
#print axioms base_witness_energy_bridge
end Erdos287

