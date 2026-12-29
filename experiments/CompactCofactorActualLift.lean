import CompactCofactorMenu
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem complete_cofactor_lift (D p e:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e) (R:ℕ→Finset ℕ) (k:ℕ→ℕ→ℕ) (N:ℤ)
    (hR:∀ i<e,∀ d∈R i,0<d∧d∣D∧d=p^(e-i)*k i d∧(k i d:ZMod p)≠0)
    (hmenu:∀ i<e,∀ r:ZMod p,∃ T⊆R i,(∑ d∈T,(k i d:ZMod p)⁻¹)=r):
    ∃ T⊆(Finset.range e).biUnion R,(p:ℤ)^e∣N+∑ d∈T,((D/d:ℕ):ℤ) := by
  apply actual_complete_layer_menu D p e hp hD hv R N
  · intro i hi d hd
    obtain ⟨hd0,hdiv,he,hk⟩:=hR i hi d hd
    refine ⟨hd0,hdiv,?_⟩
    have hk0:0<k i d:=by
      by_contra h
      have hz:k i d=0:=by omega
      simp [hz] at hk
    have hkn:¬p∣k i d:=fun h=>hk ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    have hf:(k i d).factorization p=0:=Nat.factorization_eq_zero_of_not_dvd hkn
    rw [he,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk0.ne',Finsupp.add_apply,
      Nat.factorization_pow_self hp,hf,add_zero]
  · intro i hi
    exact cofactor_menu_transfer D p e i hp hD hv (by omega) (R i) (k i) (hR i hi) (hmenu i hi)
#print axioms complete_cofactor_lift
end Erdos287.FreeLayerLift
