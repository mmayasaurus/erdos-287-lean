import CompositeContactAsymptotic
import RoughFamilyFourierMenu
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 400000

/-- The ordinary-contact estimate for the full composite partner
does not depend on the size of its power-of-two factor. -/
theorem rough_partner_ordinary_interval_loss (t e U V K k j b D :ℕ)
    (ht:0<t) (hto:Odd t) (hUV:U≤V)
    (hbudget:∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)
    (hj:16≤j) (hk:2*j≤k) (hcount:16*t.primeFactors.card≤2^j)
    (hX:2^(8*k)≤(V-U+1)/K+1) (hK:K≤2^b) (hKT:K≤V-U+1)
    (hmargin:66*D*(b+2)≤k):
    D*(ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1 := by
  classical
  let A:=2^e*t
  let T:=V-U+1
  let O:=ordinaryNeighborBad A U V K
  let f:=fun s:ℕ=>s-U
  let B:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T (-1)))
  have hO:O.image f⊆B:=by
    intro i hi
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hUs,hsV,m,r,sg,hm,hmK,hr,hsg,he⟩:=(mem_ordinaryNeighborBad _ _ _ _ _).mp hs
    have hi:f s<T:=by dsimp [f,T];omega
    have hcast:(U:ℤ)+(f s:ℤ)=(s:ℤ):=by exact_mod_cast Nat.add_sub_of_le hUs
    have hmem:=signedContactSet_contains A m U T (f s) r sg hm hi hr hsg (by rw [hcast];exact he)
    rcases hsg with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
  have hinj:Set.InjOn f (↑O:Set ℕ):=by
    intro s hs r hr he
    change s-U=r-U at he
    have h1:=((mem_ordinaryNeighborBad _ _ _ _ _).mp hs).1
    have h2:=((mem_ordinaryNeighborBad _ _ _ _ _).mp hr).1
    omega
  have hcard:O.card≤B.card:=by
    rw [←Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hO
  exact (Nat.mul_le_mul_left D hcard).trans
    (rough_partner_actual_contact t e U T K k j b D ht hto hj hk hbudget hcount hX hK hKT hmargin)

/-- A uniform arbitrary-tag contact bound, combining the original
ordinary-prime sieve with the new composite proper-power estimate. -/
theorem eventual_variable_tag_contact_loss (d L c C D:ℕ) (hd:0<d) (hC:0<C):
    ∀ᶠ r:ℕ in atTop,∀ M t e U V K k j b:ℕ,
      2^(4*r)≤M→M≤2^(4*d*r)→0<t→Odd t→U≤V→
      2^e*t≤M→K≤L*r^c→2^(4*r)≤V-U+1→M≤C*(2^e*t)*(V-U+1)→
      (∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)→
      16≤j→2*j≤k→16*t.primeFactors.card≤2^j→
      2^(8*k)≤(V-U+1)/K+1→K≤2^b→K≤V-U+1→132*D*(b+2)≤k→
      D*(properNeighborBad (2^e*t) U V M K∪ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1 := by
  filter_upwards [eventual_composite_proper_power_fraction d L c C (2*D) hd hC] with r h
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
#print axioms rough_partner_ordinary_interval_loss
#print axioms eventual_variable_tag_contact_loss
end Erdos287
