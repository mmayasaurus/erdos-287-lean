import VariableTagContact
import CompositeWideContact
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 400000
/-- A uniform arbitrary-tag contact bound, combining the original
ordinary-prime sieve with the new composite proper-power estimate. -/
theorem eventual_variable_tag_contact_loss_wide (d L c C D:ℕ) (hd:0<d) (hC:0<C):
    ∀ᶠ r:ℕ in atTop,∀ M t e U V K k j b:ℕ,
      2^(4*r)≤M→M≤2^(4*d*r)→0<t→Odd t→U≤V→
      2^e*t≤M→K≤L*r^c→2^(2*r)≤V-U+1→M≤C*(2^e*t)*(V-U+1)→
      (∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)→
      16≤j→2*j≤k→16*t.primeFactors.card≤2^j→
      2^(8*k)≤(V-U+1)/K+1→K≤2^b→K≤V-U+1→132*D*(b+2)≤k→
      D*(properNeighborBad (2^e*t) U V M K∪ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1 := by
  filter_upwards [eventual_composite_proper_power_fraction_wide d L c C (2*D) hd hC] with r h
  intro M t e U V K k j b hMlo hMhi ht hto hUV hAM hK hW hscale hbudget hj hk hcount hX hK' hKT hmargin
  let A:=2^e*t
  let P:=properNeighborBad A U V M K
  let O:=ordinaryNeighborBad A U V K
  have hP:(2*D)*P.card≤V-U+1:=h M A K (V-U+1) P hMlo hMhi
    (mul_pos (pow_pos (by decide) _) ht) hAM hK hW hscale
    (fun s hs=>((mem_properNeighborBad _ _ _ _ _ _).mp hs).2.2)
  have hO:(2*D)*O.card≤V-U+1:=
    rough_partner_ordinary_interval_loss t e U V K k j b (2*D) ht hto hUV hbudget hj hk hcount
      hX hK' hKT (by nlinarith only [hmargin])
  have hU:=Nat.mul_le_mul_left (2*D) (Finset.card_union_le P O)
  change D*(P∪O).card≤V-U+1
  nlinarith only [hP,hO,hU]
#print axioms eventual_variable_tag_contact_loss_wide
end Erdos287
