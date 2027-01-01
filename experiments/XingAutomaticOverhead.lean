import XingExplicitLoss
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The logarithmic overhead is selected after actual band alignment,
so the theorem need not assume an independently supplied loss exponent. -/
theorem xing_supply_automatic_overhead :
    ∃ J:ℕ,∀ z Z r c X q:ℕ,0<r→q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      (4*r+3)*max J (4*(r+c+12))≤4*z→
      16*(z+1)*r≤2^(4*(r+c+12))→
      ∃ j b S, j≤z ∧ z<(r+1)*j ∧ c+r+r*j+j/2+10≤z ∧
      b≤Nat.log 2 (16*(z+1)*r)+1 ∧
      2^(z-(j+b*r))≤(S:Finset ℕ).card ∧
      ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1)) := by
  obtain ⟨J,hJ⟩:=xing_arbitrary_endpoint_supply
  refine ⟨J,?_⟩
  intro z Z r c X q hr hq hq3 hX hXZ hzlo hzhi hw hscale hcost
  obtain ⟨j,hjJ,hjr,hlo,hhi,P,S,hP,hS,hprop⟩:=hJ z Z r c X q hr hq hq3 hX hXZ hzlo hzhi hw hscale
  have hrj:j≤r*j:=by simpa using Nat.mul_le_mul_right j (show 1≤r by omega)
  have hjz:j≤z:=by omega
  have hcost':16*(j+1)*r≤2^j:=
    ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hjz 1))).trans hcost).trans (Nat.pow_le_pow_right (by decide) hjr)
  have hlarge:16*(j+1)≤2^j:=by
    have hh:16*(j+1)≤16*(j+1)*r:=by simpa using Nat.mul_le_mul_left (16*(j+1)) (show 1≤r by omega)
    exact hh.trans hcost'
  obtain ⟨b,hb,hcb,hbl⟩:=xing_log_overhead j r hr hcost'
  have hbl':b≤Nat.log 2 (16*(z+1)*r)+1:=hbl.trans (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hjz 1)))) 1)
  have hx:4*z<4*(r*j)+4*j:=by
    rw [show (r+1)*j=r*j+j by ring] at hlo
    omega
  exact ⟨j,b,S,hjz,hlo,hhi,hbl',xing_supply_power_budget z j r b P.card S.card hr hb hlarge hcb hP hS hx,hprop⟩

#print axioms xing_supply_automatic_overhead
end Erdos287
