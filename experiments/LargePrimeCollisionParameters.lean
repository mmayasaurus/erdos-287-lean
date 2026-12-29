import RoughSupplyAssembly
import LargePrimeCollisionTag
import WideTagGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem rough_protected_menu_parameters_avoid_layer_collision_tag (M p j W Y e U V D N R K n L a B0 C0:ℕ)
    (hp:p.Prime) (hp2:p≠2) (hj:0<j∧j≤Nat.log p M)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.factorization 2=1∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:8*(V-U+1)≤D*E.card)
    (S:Finset ℕ)
    (hSpos:∀ x∈S,0<x∧x≤M∧x.divisors.card≤B0)
    (hSbudget:32000*2^e*S.card*B0≤p^j*C0)
    (hSactive:∀ q∈J,(S.filter (fun x=>p^j*q∣x)).card≤C0)
    (hC0:8*C0≤E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hJne:∀ q∈J,q≠p) (hq2:∀ q∈J,q≠2)
    (he:0<e) (hsize:10000000*(W+1)≤Nat.sqrt (p^j/2^e))
    (hdt:2^e≤p^j*W/2^e) (hbuf:5*Y*W<2^e)
    (hphys:(2*W+1)*p^j*V≤M)
    (hscale:M≤80*(p^j*W)*(V-U+1))
    (hn:2≤n) (hL:L≤n) (hT:5*(p^j*W/2^e)≤2^n)
    (hK0:0<K) (hK:K≤L*n^a) (hlog:Nat.log 2 M≤n)
    (hwidth:n^(a+2+8*(648*D*(a+3)+44))≤V-U+1)
    (hpow:(256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*a+4)
       +16*D*L*n^(a+3)≤V-U+1)
    (hM:16*80*D*L*n^(a+3)≤M.sqrt)
    (hcontact:∀ t k z b T:ℕ,0<t→Odd t→t≤T→
      (∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)→p^j*W<2^e*t→2^e*t≤M→
      16≤z→2*z≤k→16*t.primeFactors.card≤2^z→
      2^(8*k)≤(V-U+1)/K+1→K≤2^b→K≤V-U+1→132*D*(b+2)≤k→
      D*(properNeighborBad (2^e*t) U V M K∪ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1)
    (hN0:2*N≤J.card)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ→ℕ,
      N≤G.card∧
      (∀ q∈G,p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
        (p^j*(s*q)).factorization 2=1∧(f q).factorization 2=e+1∧
        (∀ r:ℕ,r.Prime → r ≠ p → r^((p^j*(s*q)).factorization r)<p^j)∧
        f q<p^j*(s*q)+p^j*s∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  obtain ⟨T,H,hH,hdt',hYT,hwide,hhi,hsep,hT5,hHhi,hHlo⟩:=
    rough_wide_tag_geometry (p^j) W Y e he (by omega) hdt hbuf hsize
  have hbudget:4*S.card*B0≤H*C0:=by
    have hh:=Nat.mul_le_mul_right C0 hHlo
    have h1:8000*2^e*(4*S.card*B0)≤8000*2^e*(H*C0):=by nlinarith only [hSbudget,hh]
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hphys':2*p^j*V*W+V*2^e*(210*H+1)≤M:=by
    have h1:=Nat.mul_le_mul_left V (show 2^e*(210*H+1)≤p^j by omega)
    have h2:V*2^e*(210*H+1)≤p^j*V:=by nlinarith only [h1]
    nlinarith only [hphys,h2]
  have hV:0<V:=by
    obtain ⟨s,hs⟩:=hEn
    exact ((hE s hs).1).trans_le (hE s hs).2.2.1
  obtain ⟨k,z,b,hz,hk,hcount,hk32,hX,hK',hKT,hmargin⟩:=
    rough_ordinary_scale n L a D (V-U+1) K T hn hL (hT5.trans hT) hK0 hK hwidth
  obtain ⟨hP,hP',hQ,hQ'⟩:=rough_power_scale M K n (V-U+1) 80 320 D L a
    (by omega) hK hlog hpow hM
  obtain ⟨s,hs,G,hG,f,hNcard,hgood,hdis,hdiv,hfull⟩:=rough_family_protected_fourier_collision_tag M p j e W Y H T U V D N R K k z b 80 B0 C0
    hp hp2 hj he hW hwp J E hEn hUV hE hD hden S hSpos hbudget hSactive hC0 hJ hJne hq2 hH hwide hhi hdt' hYT hsep
    hphys' hz hk hcount hX hK' hKT hmargin (by decide) hscale hP hP' (by
      intro t ht hto htT hcost hlo hup
      have hlogt:t.primeFactors.card≤Nat.log 2 T:=Nat.le_log_of_pow_le (by decide) ((rough_partner_factor_card t ht).trans htT)
      have hA:2^e*t≤M:=by
        have hh:=Nat.mul_le_mul_left V hup
        have hmul:(2^e*t)*V≤M:=by nlinarith only [hh,hphys']
        exact (Nat.le_mul_of_pos_right _ hV).trans hmul
      exact hcontact t k z b T ht hto htT hcost hlo hA hz hk ((Nat.mul_le_mul_left 16 hlogt).trans hcount) hX hK' hKT (by nlinarith only [hmargin]))
    hN0 hR hN hN2 hN3
  refine ⟨s,hs,G,hG,f,hNcard,?_,hdis,hdiv,hfull⟩
  intro q hq
  obtain ⟨ha,hb,hv,htag1,htag2,hmax,hgap,hrest⟩:=hgood q hq
  have hspos:0<s:=(hE s hs).1
  have hlt:s*2^e*(210*H+1)<p^j*s:=by
    have hh:=Nat.mul_lt_mul_of_pos_right (show 2^e*(210*H+1)<p^j by omega) hspos
    nlinarith only [hh]
  have hfin:f q<p^j*(s*q)+p^j*s:=by omega
  exact ⟨ha,hb,hv,htag1,htag2,hmax,hfin,hrest⟩

#print axioms rough_protected_menu_parameters_avoid_layer_collision_tag
end Erdos287
