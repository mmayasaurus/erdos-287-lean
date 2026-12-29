import SlopedColumnAllocation
import DyadicPartnerSeparation
import ProtectedHighCarrierLayer
open scoped BigOperators
namespace Erdos287
theorem rough_family_actual_fourier_dyadic_tag (M p j e W Y H T U V D N R:ℕ)
    (hp:p.Prime) (hp2:p≠2) (hj:0<j∧j≤Nat.log p M) (he:0<e)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (t:ℕ→ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.factorization 2=1∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:8*(V-U+1)≤D*E.card)
    (S:Finset ℕ) (hS:∀ q∈J,4*((S.filter (fun x=>p^j*q∣x)).card+(S.filter (fun x=>2^e*t q∣x)).card)≤E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hq2:∀ q∈J,q≠2)
    (ht:∀ q∈J,0<t q∧Odd (t q)∧t q≤T∧
       p^j*q<2^e*t q∧2^e*t q≤p^j*q+2^e*(210*H+1))
    (hdt:2^e≤T) (hbuf:Y*T<p^j)
    (hsep:2*(2^e*(210*H+1))<p^j)
    (hM:2*p^j*V*W+V*2^e*(210*H+1)≤M)
    (A B:ℕ→Finset ℕ)
    (hA:∀ q∈J,D*(A q).card≤V-U+1)
    (hB:∀ q∈J,D*(B q).card≤V-U+1)
    (hN0:2*N≤J.card)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ → ℕ,
      N≤G.card∧
      (∀ q∈G,f q=s*(2^e*t q)∧(p^j*(s*q)).factorization 2=1∧(f q).factorization 2=e+1)∧
      (∀ q∈G,s∉A q∪B q∧p^j*(s*q)∉S∧f q∉S∧
        (p^j*(s*q)).factorization p=j∧
        (∀ r:ℕ,r.Prime → r ≠ p → r^((p^j*(s*q)).factorization r)<p^j)∧
        f q≤p^j*(s*q)+s*2^e*(210*H+1)∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
              (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j))∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ z:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=z := by
  classical
  obtain ⟨s,hs,hG⟩:=rough_family_avoid_slope_sites E J S (V-U+1) D A B (fun q=>p^j*q) (fun q=>2^e*t q) hEn hD hden hS hA hB
    (fun q hq=>mul_pos (pow_pos hp.pos _) (hJ q hq).1.pos)
    (fun q hq=>mul_pos (pow_pos (by decide) _) (ht q hq).1)
  let G:=J.filter (fun q=>s∉A q∪B q∧p^j*q*s∉S∧2^e*t q*s∉S)
  let f:=fun q=>s*(2^e*t q)
  let L:=s*2^e*(210*H+1)
  have hGsub:G⊆J:=Finset.filter_subset _ _
  have hNG:N≤G.card:=by change J.card≤2*G.card at hG;omega
  obtain ⟨hs0,hsU,hsV,hse,hsdy,hsc,hsm⟩:=hE s hs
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
  have hNGq:(N:ℝ)≤G.card:=by exact_mod_cast hNG
  obtain ⟨hd,hf⟩:=mixed_column_actual_pair_menu M p j s W R hp hs0 hsc hj G f hW hwp hJG hR
    (hN.trans hNGq) (hN2.trans_le hNGq) (hN3.trans_le (pow_le_pow_left₀ (by positivity) hNGq 3))
  refine ⟨s,hs,G,hGsub,f,hNG,(fun q hq=>⟨rfl,exact_dyadic_pair_valuations p j s q e (t q) hp hp2 (hJ q (hGsub hq)).1 (hq2 q (hGsub hq)) hs0 hsdy (ht q (hGsub hq)).1 (by obtain ⟨_,ho,_,_,_⟩:=ht q (hGsub hq); obtain ⟨z,hz⟩:=ho;omega)⟩),?_,hdis',hd,hf⟩
  intro q hq
  have hgq: s∉A q∪B q∧p^j*q*s∉S∧2^e*t q*s∉S:=(Finset.mem_filter.mp hq).2
  have hact:p^j*(s*q)∉S:=by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hgq.2.1
  have hpart:f q∉S:=by simpa [f,Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hgq.2.2
  have hqP: q.Prime:=(hJ q (hGsub hq)).1
  have hcop:(s*q).Coprime p:=Nat.Coprime.mul_left hsc (hJ q (hGsub hq)).2.2.2
  have hqT:q≤T:=by
    obtain ⟨ht0,hto,htT,hlo,hhi⟩:=ht q (hGsub hq)
    have hpow:2^e≤p^j:=by
      have h:2^e*1≤2^e*(210*H+1):=Nat.mul_le_mul_left _ (by omega)
      omega
    have hm:=Nat.mul_le_mul_right q hpow
    have hh:2^e*q<2^e*t q:=hm.trans_lt hlo
    exact (Nat.lt_of_mul_lt_mul_left hh).le.trans htT
  obtain ⟨hval,hmax⟩:=protected_high_carrier_layers p j s q Y T hp hj.1 hs0 hqP.pos hsm hqT hbuf
    (hp.coprime_iff_not_dvd.mp hcop.symm)
  exact ⟨hgq.1,hact,hpart,hval,hmax,(hg q hq).2.1,(hg q hq).1,(hJG q hq).2.2.2.2.2.2.1,(hg q hq).2.2.1,(hg q hq).2.2.2⟩

#print axioms rough_family_actual_fourier_dyadic_tag
end Erdos287
