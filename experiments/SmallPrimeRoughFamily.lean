import SmallPrimeMixedMenu
import RoughFamilyFourierMenu
open scoped BigOperators
namespace Erdos287
theorem rough_family_actual_linear (M p j e W Y H T U V D N:ℕ)
    (hp:p.Prime) (hj:0<j∧j≤Nat.log p M) (he:0<e)
    (hW:1<W)
    (J E:Finset ℕ) (t:ℕ→ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧(p=2∨s%2=0)∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:4*(V-U+1)≤D*E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (ht:∀ q∈J,0<t q∧Odd (t q)∧t q≤T∧
       p^j*q<2^e*t q∧2^e*t q≤p^j*q+2^e*(210*H+1))
    (hdt:2^e≤T) (hbuf:Y*T<p^j)
    (hsep:2*(2^e*(210*H+1))<p^j)
    (hM:2*p^j*V*W+V*2^e*(210*H+1)≤M)
    (A B:ℕ→Finset ℕ)
    (hA:∀ q∈J,D*(A q).card≤V-U+1)
    (hB:∀ q∈J,D*(B q).card≤V-U+1)
    (hN0:2*N≤J.card)
    (hNp:p≤N+1):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ → ℕ,
      N≤G.card∧
      (∀ q∈G,f q=s*(2^e*t q))∧
      (∀ q∈G,s∉A q∪B q∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧(p^j*(s*q))%2=0∧
              (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j))∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ z:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=z := by
  classical
  obtain ⟨s,hs,hG⟩:=rough_family_retained_columns E J (V-U+1) D A B hEn hD hden hA hB
  let G:=J.filter (fun q=>s∉A q∪B q)
  let f:=fun q=>s*(2^e*t q)
  let L:=s*2^e*(210*H+1)
  have hGsub:G⊆J:=Finset.filter_subset _ _
  have hNG:N≤G.card:=by change J.card≤2*G.card at hG;omega
  obtain ⟨hs0,hsU,hsV,hse,hsc,hsm⟩:=hE s hs
  have hL:2*L<p^j*s:=by
    have hh:=Nat.mul_lt_mul_of_pos_right hsep hs0
    dsimp [L]
    nlinarith only [hh]
  have hg:∀ q∈G,p^j*(s*q)<f q∧f q≤p^j*(s*q)+L∧f q%2=0∧
       (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j):=by
    intro q hq
    obtain ⟨ht0,hto,htT,h1,h2⟩:=ht q (hGsub hq)
    have htodd:t q%2=1:=by obtain ⟨v,hv⟩:=hto;omega
    have hlow:=Nat.mul_lt_mul_of_pos_left h1 hs0
    have hhi:=Nat.mul_le_mul_left s h2
    refine ⟨by dsimp [f];nlinarith only [hlow],by dsimp [f,L];nlinarith only [hhi],?_,?_⟩
    · apply Nat.mod_eq_zero_of_dvd
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 he.ne') _) _
    · intro r hr
      exact ((bounded_prime_powers_mul s (2^e*t q) Y T hs0.ne'
        (Nat.mul_pos (pow_pos (by decide) _) ht0).ne' hsm
        (dyadic_odd_power_bound e (t q) T ht0 htodd hdt htT)) r hr).trans_lt hbuf
  obtain ⟨hinj,hdis⟩:=mixed_column_partner_disjoint G (p^j) s L f (pow_pos hp.pos _) hs0 hL
    (fun q hq=>⟨(hg q hq).2.1,by have hh:=(hg q hq).1;omega⟩)
  have heq:∀ q∈G,(min (p^j*(s*q)) (f q),max (p^j*(s*q)) (f q))=(p^j*(s*q),f q):=by
    intro q hq
    have hh: p^j*(s*q)≤f q:=(hg q hq).1.le
    simp [min_eq_left hh,max_eq_right hh]
  have hdis':(↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)):=by
    have hh:G.image (fun q=>(min (p^j*(s*q)) (f q),max (p^j*(s*q)) (f q)))=G.image (fun q=>(p^j*(s*q),f q)):=Finset.image_congr heq
    rwa [←hh]
  have hJG:∀ q∈G,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j:=by
    intro q hq
    obtain ⟨hqP,hlo,hhi,hcop⟩:=hJ q (hGsub hq)
    obtain ⟨h1,h2,h3,hval⟩:=hg q hq
    have hbound:p^j*(s*q)≤2*p^j*V*W:=by
      have hh:=Nat.mul_le_mul_left (p^j) (Nat.mul_le_mul hsV hhi)
      nlinarith only [hh]
    have hLb:L≤V*2^e*(210*H+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsV)
    have hfM:f q≤M:=by omega
    have hfv:(f q).factorization p<j:=by
      by_contra! hn
      exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos hn)) (hval p hp)
    exact ⟨hqP,hlo,hhi,hcop,h1.le.trans hfM,by omega,hfM,hfv⟩
  obtain ⟨hd,hf⟩:=mixed_column_linear_menu M p j s hp hs0 hsc hj G f
    (fun q hq=>by
      obtain ⟨hqp,_,_,hcop,hM,hf0,hfM,hfv⟩:=hJG q hq
      exact ⟨hqp.pos,hcop,hM,hf0,hfM,hfv⟩) (by omega)
  refine ⟨s,hs,G,hGsub,f,hNG,(fun q _=>rfl),?_,hdis',hd,hf⟩
  intro q hq
  have hpar:(p^j*(s*q))%2=0:=by
    apply Nat.mod_eq_zero_of_dvd
    rcases hse with rfl|h
    · exact dvd_mul_of_dvd_left (dvd_pow_self 2 hj.1.ne') _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
  exact ⟨(Finset.mem_filter.mp hq).2,(hg q hq).1,(hJG q hq).2.2.2.2.2.2.1,(hg q hq).2.2.1,hpar,(hg q hq).2.2.2⟩


#print axioms rough_family_actual_linear
end Erdos287

namespace Erdos287
theorem rough_family_protected_linear (M p j e W Y H T U V D N K k z b C C':ℕ)
    (hp:p.Prime) (hj:0<j∧j≤Nat.log p M) (he:0<e)
    (hW:1<W)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧(p=2∨s%2=0)∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:4*(V-U+1)≤D*E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hJne:∀ q∈J,q≠p)
    (hH:0<H) (hwide:8*(2*T.sqrt+1)≤H)
    (hhi:p^j*(2*W)/2^e+210*H+1≤T)
    (hdt:2^e≤T) (hbuf:Y*T<p^j)
    (hsep:2*(2^e*(210*H+1))<p^j)
    (hM:2*p^j*V*W+V*2^e*(210*H+1)≤M)
    (hz:16≤z) (hk:2*z≤k) (hcount:16*Nat.log 2 T≤2^z)
    (hX:2^(8*k)≤(V-U+1)/K+1) (hK:K≤2^b) (hKT:K≤V-U+1)
    (hmargin:324*D*(b+2)≤k) (hC:0<C) (hC':0<C')
    (hscale:M≤C*(p^j*W)*(V-U+1))
    (hscale':M≤C'*(2^e)^2*(V-U+1))
    (hT:2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤V-U+1)
    (hM':2*C*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤M.sqrt)
    (hT':4*C'*((2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))))^2≤V-U+1)
    (hT2':2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)))≤V-U+1)
    (hN0:2*N≤J.card)
    (hNp:p≤N+1):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ→ℕ,
      N≤G.card∧
      (∀ q∈G,p^j*(s*q)<f q∧f q≤M∧f q%2=0∧(p^j*(s*q))%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  classical
  obtain ⟨t,ht⟩:=rough_column_quotient_family J (p^j) W e T H he hH hwide
    (fun q hq=>(hJ q hq).2.2.1) hhi
  let A:=fun q=>properNeighborBad (p^j*q) U V M K∪ordinaryNeighborBad (p^j*q) U V K
  let B:=fun q=>properNeighborBad (2^e*t q) U V M K∪ordinaryNeighborBad (2^e*t q) U V K
  have hA:∀ q∈J,D*(A q).card≤V-U+1:=by
    intro q hq
    obtain ⟨hqp,hqlo,hqhi,hqcop⟩:=hJ q hq
    have hqs:M≤C*(p^j*q)*(V-U+1):=by
      apply hscale.trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqlo.le))
    exact active_column_interval_contact_loss p q j U V M K k b D C hp hqp (by omega)
      (Ne.symm (hJne q hq)) hj.1 hUV (by omega) hX hK hKT hmargin hC hqs hT hM'
  have hB:∀ q∈J,D*(B q).card≤V-U+1:=by
    intro q hq
    obtain ⟨ht0,hto,htT,hcost,hlo,hhi⟩:=ht q hq
    have hlog:(t q).primeFactors.card≤Nat.log 2 T:=
      Nat.le_log_of_pow_le (by decide) ((rough_partner_factor_card (t q) ht0).trans htT)
    exact rough_partner_interval_contact_loss (t q) e U V M K k z b D C' ht0 hto hUV hcost hz hk
      ((Nat.mul_le_mul_left 16 hlog).trans hcount) hX hK hKT (by nlinarith only [hmargin]) hC' hscale' hT' hT2'
  -- Reuse the exact menu lemma, then recover the specific partner map
  -- by retaining its defining equality in the conclusion below.
  obtain ⟨s,hs,G,hG,f,hNG,hfdef,hgood,hdis,hd,hf⟩:=rough_family_actual_linear M p j e W Y H T U V D N hp hj he hW
    J E t hEn hUV hE hD hden hJ (fun q hq=>by
      obtain ⟨h0,h1,h2,_,h3,h4⟩:=ht q hq
      exact ⟨h0,h1,h2,h3,h4⟩) hdt hbuf hsep hM A B hA hB hN0 hNp
  refine ⟨s,hs,G,hG,f,hNG,?_,hdis,hd,hf⟩
  intro q hq
  obtain ⟨hbad,hlo,hfM,hpar,hparA,hlow⟩:=hgood q hq
  refine ⟨hlo,hfM,hpar,hparA,hlow,?_⟩
  intro m l r σ hm hmK hl hr hpow hσ
  have hU:U≤s:=(hE s hs).2.1
  have hV:s≤V:=(hE s hs).2.2.1
  have hbadA:s∉A q:=fun h=>hbad (Finset.mem_union_left _ h)
  have hbadB:s∉B q:=fun h=>hbad (Finset.mem_union_right _ h)
  have hact:=no_large_prime_power_neighbor (p^j*q) U V M K s hU hV
    (fun h=>hbadA (Finset.mem_union_right _ h)) (fun h=>hbadA (Finset.mem_union_left _ h))
    m l r σ hm hmK hl hr hpow hσ
  have hpart:=no_large_prime_power_neighbor (2^e*t q) U V M K s hU hV
    (fun h=>hbadB (Finset.mem_union_right _ h)) (fun h=>hbadB (Finset.mem_union_left _ h))
    m l r σ hm hmK hl hr hpow hσ
  constructor
  · convert hact using 1 <;> push_cast <;> ring
  · rw [hfdef q hq]
    convert hpart using 1 <;> push_cast <;> ring

#print axioms rough_family_protected_linear
end Erdos287
