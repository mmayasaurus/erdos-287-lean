import DyadicPartnerPrunedFamily
import MixedColumnActualPairMenu
open scoped BigOperators
namespace Erdos287
/-- The algebraic partner construction plus a finite exception
budget yields actual mixed-row Fourier menus. The partners
are strictly lower-layer, even, and close to the active sites. -/
theorem dyadic_partner_fourier_menu (M p j s W Y H R N:ℕ)
    (hp:p.Prime)(hj:0<j∧j≤Nat.log p M)(hs:0<s)(hsc:s.Coprime p)
    (hsm:boundedPrimePowers s Y)
    (J Bad:Finset ℕ)(hW:1<W)(hwp:2*W≤p)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hlarge:16≤p^j*W)
    (hbuf:Y*(4*Nat.sqrt (p^j*W)+2*H+10)<p^j)
    (hgap:2*Nat.sqrt (p^j*W)*(2*H+2)<p^j)
    (hM:2*p^j*s*W+s*Nat.sqrt (p^j*W)*(2*H+2)≤M)
    (hcount:H*N+Bad.card<H*(J.card+1))
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ G⊆J,∃ f:ℕ → ℕ,∃ L:ℕ,
      N≤G.card∧2*L<p^j*s∧L≤s*Nat.sqrt (p^j*W)*(2*H+2)∧
      (∀ q∈G,p^j*(s*q)<f q∧f q≤p^j*(s*q)+L∧f q%2=0∧f q∉Bad∧
        ∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ t:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=t := by
  obtain ⟨G,hG,f,L,hcharge,hsep,hL,hgood,hinj,hdis⟩:=dyadic_partner_pruned_family J Bad (p^j) s W Y H hs (pow_pos hp.pos _) (by omega) hsm
    (fun q hq=>⟨(hJ q hq).2.1.le,(hJ q hq).2.2.1⟩) hlarge hbuf hgap
  have hNG:N≤G.card:=by
    by_contra! hn
    have h1:G.card+1≤N:=by omega
    have h2:=Nat.mul_le_mul_left H h1
    have h3:G.card≤J.card:=Finset.card_le_card hG
    have hh:H*(J.card-G.card)+H*G.card=H*J.card:=by rw [←Nat.mul_add,Nat.sub_add_cancel h3]
    nlinarith only [h2,hh,hcharge,hcount]
  have hJG:∀ q∈G,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j:=by
    intro q hq
    obtain ⟨hqP,hlo,hhi,hcop⟩:=hJ q (hG hq)
    obtain ⟨h1,h2,h3,h4,hval⟩:=hgood q hq
    have hbound:p^j*(s*q)≤2*p^j*s*W:=by
      have hh:=Nat.mul_le_mul_left (p^j*s) hhi
      nlinarith only [hh]
    have hfM:f q≤M:=by omega
    have hfv:(f q).factorization p<j:=by
      by_contra! hn
      exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos hn)) (hval p hp)
    exact ⟨hqP,hlo,hhi,hcop,h1.le.trans hfM,by omega,hfM,hfv⟩
  have hNGq:(N:ℝ)≤G.card:=by exact_mod_cast hNG
  obtain ⟨hd,hf⟩:=mixed_column_actual_pair_menu M p j s W R hp hs hsc hj G f hW hwp hJG hR (hN.trans hNGq) (hN2.trans_le hNGq)
    (hN3.trans_le (pow_le_pow_left₀ (by positivity) hNGq 3))
  exact ⟨G,hG,f,L,hNG,hsep,hL,hgood,hdis,hd,hf⟩
#print axioms dyadic_partner_fourier_menu
end Erdos287
