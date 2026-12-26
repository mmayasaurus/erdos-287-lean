import SecondDyadicEndpointCriterion
import EndpointHalfMass
open scoped BigOperators
namespace Erdos287

/-- The singleton second-layer carrier cannot be a required
endpoint. The exact sum-one premise supplies dyadic divisibility. -/
theorem singleton_second_endpoint_impossible (A:Finset ℕ) (a M:ℕ)
    (ha:0<a) (hA:A⊆Finset.Icc a M) (he:2≤Nat.log 2 M)
    (hs:(∑ n∈A,(1:ℚ)/n)=1) :
    let Q:=2^(Nat.log 2 M-1)
    (3*Q<a ∨ M<3*Q→Q∉A) ∧ (Q<a ∨ M<Q→3*Q∉A) := by
  dsimp only
  let Q:=2^(Nat.log 2 M-1)
  have hb:∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
  letI:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have hD:2^Nat.log 2 M∣Nat.lcmUpto M:=(power_layer_lcm_unit M 2).1
  have hmod:=sum_one_modular_pass A M (2^Nat.log 2 M) hb hD hs
  have hpass:=Nat.dvd_iff_mod_eq_zero.mpr hmod
  have hpair:=second_dyadic_layer_pair A M he hb hpass
  constructor
  · intro ho hn
    have hh:=Finset.mem_Icc.mp (hA (hpair.mp hn))
    omega
  · intro ho hn
    have hh:=Finset.mem_Icc.mp (hA (hpair.mpr hn))
    omega
#print axioms singleton_second_endpoint_impossible
end Erdos287
