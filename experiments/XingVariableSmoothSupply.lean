import XingEventualPowerSupply
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- Explicit shrinking smoothness threshold, with no fixed-power parameter.
The factor cutoff is 2^(floor(z/(log₂ z+1))+1), and the count loses only
that same exponent plus a quadratic logarithmic overhead. -/
theorem xing_variable_smooth_supply (c:ℕ) :
    ∀ᶠ z:ℕ in atTop,∀ Z X q:ℕ,q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      let r:=Nat.log 2 z+1
      let k:=z/r
      ∃ S:Finset ℕ,2^(z-(k+(2*r+5)*r))≤S.card ∧
        ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
          (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(k+1)) := by
  obtain ⟨J,hJ⟩:=xing_log_scale_supply
  filter_upwards [xing_eventual_log_separation J c,eventually_gt_atTop (0:ℕ)] with z hs hz
  intro Z X q hq hq3 hX hXZ hZlo hZhi hw
  dsimp
  obtain ⟨j,S,hj,hS,hprop⟩:=hJ z Z c X q hz hq hq3 hX hXZ hZlo hZhi hw hs
  refine ⟨S,(Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.add_le_add_right hj _) z)).trans hS,?_⟩
  intro n hn
  obtain ⟨hn0,hno,hnq,hlo,hhi,hf⟩:=hprop n hn
  exact ⟨hn0,hno,hnq,hlo,hhi,fun p hp hpn=>⟨(hf p hp hpn).1,
    (hf p hp hpn).2.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hj 1))⟩⟩

#print axioms xing_variable_smooth_supply
end Erdos287
