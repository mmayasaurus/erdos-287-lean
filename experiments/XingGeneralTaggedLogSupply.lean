import XingTaggedLogSeparation
import XingGeneralTaggedAlignedSupply
import XingSupplyLogScale
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The original logarithmic smoothness exponent and cardinality loss
survive polynomially growing tags. No separate band-alignment assumption
is needed at sufficiently large scales. -/
theorem xing_tagged_log_supply_general (p₀ p₁ C c d:ℕ) (hp₀:p₀.Prime) (hp₁:p₁.Prime) (hne:p₀≠p₁) (ho₀:Odd p₀) (ho₁:Odd p₁) (hc:p₀*p₁≤2^C):
    ∀ᶠ z:ℕ in atTop,∀ Z X q A K:ℕ,q.Prime→3≤q→0<A→¬p₀∣A→¬p₁∣A→
      0<K→K≤2^(d*(Nat.log 2 z+1))→0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      let r:=Nat.log 2 z+1
      ∃ L R:ℕ,∃ S:Finset ℕ,K<L∧K<R∧2^(z-(z/r+(2*r+5)*r))≤S.card ∧
      (∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(z/r+1))∧L∣A*n-1∧R∣A*n+1) ∧
      ∀ p:ℕ,p.Prime→p≠p₀→p≠p₁→p.Coprime L∧p.Coprime R := by
  obtain ⟨J,hJ⟩:=xing_tagged_aligned_supply_general p₀ p₁ C hp₀ hp₁ hne ho₀ ho₁ hc
  filter_upwards [xing_tagged_log_separation J (c+C) d,eventually_gt_atTop (0:ℕ)] with z hsep hz
  intro Z X q A K hq hq3 hA ha3 ha5 hK hKb hX hXZ hZlo hZhi hw
  dsimp
  let r:=Nat.log 2 z+1
  let b:=d*r
  have hr:0<r:=by dsimp [r];omega
  obtain ⟨j,hjJ,hjr,hlo,hhi⟩:=xing_tagged_alignment z r (c+C) b J hr hsep
  obtain ⟨L,R,P,S,hl,ht,hP,hS,hprop,hprime⟩:=hJ z Z r c j b X q A K hjJ hr hq hq3 hA ha3 ha5 hK hKb hX hXZ hZlo hZhi hw hlo (by omega)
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
  refine ⟨L,R,S,hl,ht,(Nat.pow_le_pow_right (by decide) hloss).trans hbudget,?_,hprime⟩
  intro n hn
  obtain ⟨hn0,hno,hnq,hx,hz,hnf,hcl,hct⟩:=hprop n hn
  exact ⟨hn0,hno,hnq,hx,hz,fun p hp hpn=>⟨(hnf p hp hpn).1,(hnf p hp hpn).2.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hjdiv 1))⟩,hcl,hct⟩

#print axioms xing_tagged_log_supply_general
end Erdos287
