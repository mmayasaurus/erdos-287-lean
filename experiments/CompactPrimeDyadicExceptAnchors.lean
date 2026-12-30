import CompactDyadicPrimeCofactor
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Use Bertrand's postulate for all but the two shallowest
2-adic valuations, where direct progression supply avoids anchors. -/
theorem dyadic_prime_row_supply (B J H M:ℕ) (K:Finset ℕ)
    (hH:3≤H) (hJ:0<J) (hM:0<M) (hfit:4*H*2^J≤B)
    (hB:400*(M+1)≤B) (hK:K.card≤4)
    (hKv:∀ x∈K,x.factorization 2≤2)
    (hMdiv:∀ q:ℕ,q.Prime→3≤q→q≤H→q∣M):
    ∃ d:ℕ→ℕ,∀ j,0<j→j≤J→B/4<d j∧d j<3*B/4∧
      (d j).factorization 2=j∧(∀ q:ℕ,q.Prime→3≤q→q≤H→¬q∣d j)∧d j∉K := by
  have hex:∀ j,0<j→j≤J→∃ d:ℕ,B/4<d∧d<3*B/4∧d.factorization 2=j∧
    (∀ q:ℕ,q.Prime→3≤q→q≤H→¬q∣d)∧d∉K:=by
    intro j hj hj'
    by_cases h:j≤2
    · have hpow:2^j≤4:=Nat.pow_le_pow_right (by decide:0<2) h
      have hscale:100*(M+1)*2^j≤B:=by
        have hh:=Nat.mul_le_mul_left (100*(M+1)) hpow
        nlinarith
      obtain ⟨F,hF,hprops⟩:=dyadic_progression_five B j M hj hM hscale
      have hn:¬F⊆K:=by intro h;have :=Finset.card_le_card h;omega
      obtain ⟨d,hd,havoid⟩:=Finset.not_subset.mp hn
      obtain ⟨hl,hh,hval,hnd⟩:=hprops d hd
      exact ⟨d,hl,hh,hval,fun q hp h3 hH=>hnd q hp h3 (hMdiv q hp h3 hH),havoid⟩
    · have hfit':4*H*2^j≤B:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) hj')).trans hfit
      obtain ⟨d,hl,hh,hval,hnd⟩:=dyadic_prime_cofactor B j H hH hj hfit'
      have havoid:d∉K:=by intro hd;have :=hKv d hd;omega
      exact ⟨d,hl,by omega,hval,hnd,havoid⟩
  classical
  let d:ℕ→ℕ:=fun j=>if h:0<j∧j≤J then Classical.choose (hex j h.1 h.2) else 0
  refine ⟨d,?_⟩
  intro j hj hj'
  simp only [d,dif_pos (show 0<j∧j≤J from ⟨hj,hj'⟩)]
  exact Classical.choose_spec (hex j hj hj')

#print axioms dyadic_prime_row_supply
end Erdos287.FreeLayerLift
