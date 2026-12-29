import CompactCompleteLayerMenu
open scoped BigOperators
namespace Erdos287.FreeLayerLift

/-- The actual denominator-cleared weights admit exact digit menus
when the relevant valuation layers have complete normalized residues. -/
theorem actual_complete_layer_menu (D p e:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e) (R:ℕ→Finset ℕ) (N:ℤ)
    (hR:∀ i<e,∀ d∈R i,0<d∧d∣D∧d.factorization p=e-i)
    (hmenu:∀ i<e,∀ r:ZMod p,∃ T⊆R i,
      (∑ d∈T,((((D/d:ℕ):ℤ)/(p:ℤ)^i):ZMod p))=r) :
    ∃ T⊆(Finset.range e).biUnion R,(p:ℤ)^e∣N+∑ d∈T,((D/d:ℕ):ℤ) := by
  apply complete_layer_menu p e hp N R _ (fun i d=>((D/d:ℕ):ℤ)/(p:ℤ)^i) _ _ hmenu
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro d hd he
    have h1: d.factorization p=e-i:=(hR i hi d hd).2.2
    have h2: d.factorization p=e-j:=(hR j hj d he).2.2
    omega
  · intro i hi d hd
    obtain ⟨hd0,hdiv,hval⟩:=hR i hi d hd
    have hv':(D/d).factorization p=i:=by
      rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv,hval]
      omega
    obtain ⟨u,hu,_⟩:=valuation_weight D d p i hp hD hd0 hdiv hv'
    rw [hu,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]

/-- A complete menu is retained by adding more available sites. -/
theorem residue_menu_mono (p:ℕ) (A B:Finset ℕ) (w:ℕ→ZMod p)
    (hAB:A⊆B) (h:∀ r:ZMod p,∃ T⊆A,(∑ d∈T,w d)=r) :
    ∀ r:ZMod p,∃ T⊆B,(∑ d∈T,w d)=r := by
  intro r
  obtain ⟨T,hT,hr⟩:=h r
  exact ⟨T,hT.trans hAB,hr⟩

#print axioms actual_complete_layer_menu
#print axioms residue_menu_mono
end Erdos287.FreeLayerLift
