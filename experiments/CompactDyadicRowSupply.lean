import CompactDyadicPartialLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem dyadic_row_supply (B e R M:ℕ) (K:Finset ℕ)
    (hB:2^e≤B) (hR:R≤e) (hM:0<M) (hscale:100*(M+1)≤2^R) (hK:K.card≤4):
    ∃ d:ℕ→ℕ,∀ j,0<j→j≤e-R→ B/4<d j ∧ d j<3*B/4 ∧
      (d j).factorization 2=j ∧ (∀ q:ℕ,q.Prime→3≤q→q∣M→¬q∣d j) ∧ d j∉K := by
  have hh:∀ j,0<j→j≤e-R→ ∃ d:ℕ,B/4<d ∧ d<3*B/4 ∧
      d.factorization 2=j ∧ (∀ q:ℕ,q.Prime→3≤q→q∣M→¬q∣d) ∧ d∉K:=by
    intro j hj hj'
    have hscale':100*(M+1)*2^j≤B:=by
      have h1:=Nat.mul_le_mul_right (2^j) hscale
      have h2:2^R*2^j≤2^e:=by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans (h2.trans hB)
    obtain ⟨F,hF,hprops⟩:=dyadic_progression_five B j M hj hM hscale'
    have hh:¬F⊆K:=by
      intro h;have :=Finset.card_le_card h;omega
    obtain ⟨d,hd,hnd⟩:=Finset.not_subset.mp hh
    exact ⟨d,(hprops d hd).1,(hprops d hd).2.1,(hprops d hd).2.2.1,(hprops d hd).2.2.2,hnd⟩
  classical
  let d:ℕ→ℕ:=fun j=>if h:0<j∧j≤e-R then Classical.choose (hh j h.1 h.2) else 0
  refine ⟨d,?_⟩
  intro j hj hj'
  simp only [d,dif_pos (show 0<j∧j≤e-R from ⟨hj,hj'⟩)]
  exact Classical.choose_spec (hh j hj hj')

#print axioms dyadic_row_supply
end Erdos287.FreeLayerLift
