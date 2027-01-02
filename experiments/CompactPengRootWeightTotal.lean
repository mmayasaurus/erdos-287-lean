import CompactPengRootWeightDensity
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

/-- Root-density weights have logarithmic total mass even if the Selberg
coefficient is bounded by six to the number of prime divisors. -/
theorem compact_root_weight_total (P:Finset ℕ) (N:ℝ)
    (hP:∀ p∈P,p.Prime) (hPN:∀ p∈P,(p:ℝ)≤N) (hN:2≤N) (hl:80≤log N)
    (c:ℕ→ℝ) (hc:∀ T∈P.powerset,|c (∏ p∈T,p)|≤(6:ℝ)^T.card):
    (∑ T∈P.powerset,|c (∏ p∈T,p)| / ((∏ p∈T,p).totient:ℝ))≤(6*log N)^6:=by
  classical
  calc
    _≤∑ T∈P.powerset,(6:ℝ)^T.card / ((∏ p∈T,p).totient:ℝ):=
      sum_le_sum (fun T hT=>div_le_div_of_nonneg_right (hc T hT) (by positivity))
    _=∏ p∈P,(1+6/((p:ℝ)-1)):=compact_root_weight_density_product P 6 hP
    _≤(6*log N)^6:=by
      let f:ℕ→ℕ:=id
      let e : {p // p∈P} ↪ OutsidePrime 1 :=
        ⟨fun p=>⟨p.1,hP p.1 p.2, (hP p.1 p.2).not_dvd_one⟩,fun a b h=>Subtype.ext (congrArg (fun x:OutsidePrime 1=>x.val) h)⟩
      let Q:=P.attach.map e
      have H:=compact_prime_abs_product_le (k:=2) Q N hN hl
        (fun p hp=>by
          obtain ⟨r,hr,rfl⟩:=mem_map.mp hp
          exact hPN r.1 r.2)
      unfold Q at H
      rw [prod_map] at H
      change (∏ x∈P.attach, (1+3*(2:ℝ)/((x.val:ℝ)-1)))≤(6*log N)^(3*2) at H
      rw [Finset.prod_attach P (fun p:ℕ=>1+3*(2:ℝ)/((p:ℝ)-1))] at H
      norm_num at H
      exact H
#print axioms compact_root_weight_total
end
end Erdos287.CompactPole
