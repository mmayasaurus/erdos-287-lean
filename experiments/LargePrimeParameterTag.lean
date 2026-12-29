import RoughSupplyAssembly
import LargePrimeProtectedTag
import RoughTaggedGeometry
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem rough_protected_menu_parameters_avoid_layer_tag (M p j W Y U V D N R K n L a:ℕ)
    (hp:p.Prime) (hp2:p≠2) (hj:0<j∧j≤Nat.log p M)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.factorization 2=1∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:8*(V-U+1)≤D*E.card)
    (S:Finset ℕ) (hS:8*(S.filter (fun x=>x.factorization 2=1∨x.factorization 2=Nat.log 2 (Nat.sqrt (p^j*W))+1)).card≤E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hJne:∀ q∈J,q≠p) (hq2:∀ q∈J,q≠2)
    (hsize:100000*(W+1)≤(Nat.sqrt (p^j*W)).sqrt)
    (hbuf:5*Y*W<Nat.sqrt (p^j*W))
    (hphys:(2*W+1)*p^j*V≤M)
    (hscale:M≤80*(p^j*W)*(V-U+1))
    (hn:2≤n) (hL:L≤n) (hT:5*Nat.sqrt (p^j*W)≤2^n)
    (hK0:0<K) (hK:K≤L*n^a) (hlog:Nat.log 2 M≤n)
    (hwidth:n^(a+2+8*(648*D*(a+3)+44))≤V-U+1)
    (hpow:(256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*a+4)
       +16*D*L*n^(a+3)≤V-U+1)
    (hM:16*80*D*L*n^(a+3)≤M.sqrt)
    (hN0:2*N≤J.card)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ→ℕ,
      N≤G.card∧
      (∀ q∈G,p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
        (p^j*(s*q)).factorization 2=1∧(f q).factorization 2=Nat.log 2 (Nat.sqrt (p^j*W))+1∧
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
  obtain ⟨e,T,H,heq,he,hH,hdt,hYT,hwide,hhi,hsep,hroot,hroot',hT5⟩:=
    rough_window_parameters_tagged (p^j) W Y (by omega) hsize hbuf
  obtain ⟨hphys',hscale'⟩:=rough_window_physical_transfer M (p^j) W V U e H 80
    (by omega) hsep hroot' hscale hphys
  obtain ⟨k,z,b,hz,hk,hcount,hk32,hX,hK',hKT,hmargin⟩:=
    rough_ordinary_scale n L a D (V-U+1) K T hn hL (hT5.trans hT) hK0 hK hwidth
  obtain ⟨hP,hP',hQ,hQ'⟩:=rough_power_scale M K n (V-U+1) 80 320 D L a
    (by omega) hK hlog hpow hM
  obtain ⟨s,hs,G,hG,f,hNcard,hgood,hdis,hdiv,hfull⟩:=rough_family_protected_fourier_dyadic_tag M p j e W Y H T U V D N R K k z b 80 320
    hp hp2 hj he hW hwp J E hEn hUV hE hD hden S (by simpa [heq] using hS) hJ hJne hq2 hH hwide hhi hdt hYT hsep
    hphys' hz hk hcount hX hK' hKT hmargin (by decide) (by decide) hscale hscale' hP hP' hQ hQ'
    hN0 hR hN hN2 hN3
  refine ⟨s,hs,G,hG,f,hNcard,?_,hdis,hdiv,hfull⟩
  intro q hq
  obtain ⟨ha,hb,hv,htag1,htag2,hmax,hgap,hrest⟩:=hgood q hq
  have hspos:0<s:=(hE s hs).1
  have hlt:s*2^e*(210*H+1)<p^j*s:=by
    have hh:=Nat.mul_lt_mul_of_pos_right (show 2^e*(210*H+1)<p^j by omega) hspos
    nlinarith only [hh]
  have hfin:f q<p^j*(s*q)+p^j*s:=by omega
  exact ⟨ha,hb,hv,htag1,by simpa [heq] using htag2,hmax,hfin,hrest⟩

#print axioms rough_protected_menu_parameters_avoid_layer_tag
end Erdos287
