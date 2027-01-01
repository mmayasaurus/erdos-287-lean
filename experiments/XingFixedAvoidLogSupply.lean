import XingFixedAvoidDyadicSupply
import XingTaggedScaleAlignment
import XingLogScaleEventually
import XingSupplyLogScale
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- A fixed forbidden prime product is compatible with the same
near-full variable smooth-number asymptotic. -/
theorem xing_fixed_avoid_log_supply (D B c:ℕ) (hD:0<D) (hDB:D≤2^B):
    ∀ᶠ z:ℕ in atTop,∀ Z X:ℕ,0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      let r:=Nat.log 2 z+1
      ∃ S:Finset ℕ,2^(z-(z/r+(2*r+5)*r))≤S.card ∧
      ∀ n∈S,0<n∧Odd n∧n.Coprime D∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(z/r+1)) := by
  obtain ⟨J,hJ⟩:=xing_fixed_avoid_aligned_supply D B hD hDB
  filter_upwards [xing_eventual_log_separation J (c+B),eventually_gt_atTop (0:ℕ)] with z hsep hz
  intro Z X hX hXZ hZlo hZhi hw
  dsimp
  let r:=Nat.log 2 z+1
  have hr:0<r:=by dsimp [r];omega
  obtain ⟨j,hjJ,hjr,hlo,hhi⟩:=xing_tagged_alignment z r (c+B) 0 J hr (by simpa [r] using hsep)
  obtain ⟨P,S,hP,hS,hprop⟩:=hJ z Z r c j X hjJ hr hX hXZ hZlo hZhi hw hlo (by omega)
  have hjdiv:j≤z/r:=(Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm];omega)
  have hjz:j≤z:=by
    have hh:j≤r*j:=by simpa using Nat.mul_le_mul_right j (show 1≤r by omega)
    omega
  have hcost:=xing_log_scale_cost z c hz
  have hcost':16*(j+1)*r≤2^j:=
    ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hjz 1))).trans hcost).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlarge:16*(j+1)≤2^j:=by
    exact (by simpa using Nat.mul_le_mul_left (16*(j+1)) (show 1≤r by omega) : 16*(j+1)≤16*(j+1)*r).trans hcost'
  obtain ⟨v,hv,hcv,hvl⟩:=xing_log_overhead j r hr hcost'
  have hv':v≤Nat.log 2 (16*(z+1)*r)+1:=hvl.trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hjz 1)))) 1)
  have hv'':v≤2*r+5:=hv'.trans (xing_log_scale_overhead z hz)
  have hbudget:=xing_supply_power_budget z j r v P.card S.card hr hv hlarge hcv hP hS (by rw [show (r+1)*j=r*j+j by ring] at hlo;omega)
  have hloss:z-(z/r+(2*r+5)*r)≤z-(j+v*r):=Nat.sub_le_sub_left (Nat.add_le_add hjdiv (Nat.mul_le_mul_right r hv'')) z
  refine ⟨S,(Nat.pow_le_pow_right (by decide) hloss).trans hbudget,?_⟩
  intro n hn
  obtain ⟨hn0,hno,hncop,hx,hz,hnf⟩:=hprop n hn
  exact ⟨hn0,hno,hncop,hx,hz,fun p hp hpn=>⟨(hnf p hp hpn).1,(hnf p hp hpn).2.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hjdiv 1))⟩⟩

#print axioms xing_fixed_avoid_log_supply
end Erdos287
