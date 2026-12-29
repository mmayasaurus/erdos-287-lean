import LargePrimeParameterTag
import ExactTaggedEligibleSupply
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem eventual_rough_physical_menu_avoid_layer_tag (d L c:ℕ) (hd:2≤d):
    ∃ D B0:ℕ,0<D∧
    ∀ M p j W a N R K n:ℕ,∀ J S:Finset ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→16≤W→2*W≤p→
    (∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧q≠p)→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*W)→
    100000*(W+1)≤(Nat.sqrt (p^j*W)).sqrt→
    (5*W)^d*(2^(d*(4*d*d)+d)* (M/(p^j*W))) < (Nat.sqrt (p^j*W))^d→
    2≤n→L≤n→5*Nat.sqrt (p^j*W)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*W)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*W)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    40*D*(S.filter (fun x=>x.factorization 2=1∨x.factorization 2=Nat.log 2 (Nat.sqrt (p^j*W))+1)).card≤M/(p^j*W)→
    2*N≤J.card→
    Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W→
    2*Real.log (2*(p:ℝ))≤(N:ℝ)→
    28*(R:ℝ)<N→
    128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3→
    ∃ s:ℕ,∃ G⊆J,∃ f:ℕ→ℕ,
      0<s∧s%2=0∧N≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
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
  obtain ⟨D0,hD0,hSupply⟩:=eventual_rough_tagged_eligible_supply d hd
  rw [eventually_atTop] at hSupply
  obtain ⟨B0,hSupply⟩:=hSupply
  let D:=2*D0
  have hD:0<D:=by dsimp [D];omega
  refine ⟨D,B0,hD,?_⟩
  intro M p j W a N R K n J S hp hp2 hj hjlog hW hwp hJ ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hS hN0 hR hN hN2 hN3
  have hB1:1000≤M/(p^j*W):=(le_max_left _ _).trans hB
  obtain ⟨U,V,hU,hUV,hVwidth,hscale,haU,hphys,hwidth0⟩:=rough_physical_interval M (p^j) W a (pow_pos hp.pos _) hW hB1 ha
  have hVtop:B0≤V:=by
    have hB2:40*(B0+1)≤M/(p^j*W):=(le_max_right _ _).trans hB
    have hh:=hB2.trans hwidth0
    omega
  obtain ⟨Y,hY,hs⟩:=hSupply V hVtop
  obtain ⟨E,hEn,hden0,hE⟩:=hs U p hU hUV hVwidth hp hp2
  have hden:8*(V-U+1)≤D*E.card:=by
    dsimp [D]
    nlinarith only [hden0]
  let S':=S.filter (fun x=>x.factorization 2=1∨x.factorization 2=Nat.log 2 (Nat.sqrt (p^j*W))+1)
  have hS':8*S'.card≤E.card:=by
    have hh:=hS.trans hwidth0
    change 40*D*S'.card≤40*(V-U+1) at hh
    have hSS:D*S'.card≤V-U+1:=by nlinarith only [hh]
    have hmul:D*(8*S'.card)≤D*E.card:=by nlinarith only [hSS,hden]
    exact Nat.le_of_mul_le_mul_left hmul hD
  have hVle:V≤M/(p^j*W):=by
    have hA:0<p^j*W:=mul_pos (pow_pos hp.pos _) (by omega)
    apply (Nat.le_div_iff_mul_le hA).mpr
    have hmul:=Nat.mul_le_mul_right (p^j*V) (show W≤2*W+1 by omega)
    nlinarith only [hphys,hmul]
  have hbuf:5*Y*W<Nat.sqrt (p^j*W):=rough_smooth_buffer Y V (p^j) W d
    (2^(d*(4*d*d)+d)) (by omega) hY
    (((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVle))).trans_lt hbuffer)
  have hwidth':n^(c+2+8*(648*D*(c+3)+44))≤V-U+1:=by omega
  have hpow':(256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3)≤V-U+1:=by
    have hh:=hpow.trans hwidth0
    omega
  obtain ⟨s,hsE,G,hG,f,hNG,hgood,hdis,hdiv,hfull⟩:=
    rough_protected_menu_parameters_avoid_layer_tag M p j W Y U V D N R K n L c hp hp2 ⟨hj,hjlog⟩
      (by omega) hwp J E hEn hUV.le hE hD hden S hS'
      (fun q hq=>by obtain ⟨h1,h2,h3,h4,h5⟩:=hJ q hq;exact ⟨h1,h2,h3,h4⟩)
      (fun q hq=>(hJ q hq).2.2.2.2) (fun q hq=>by have :=(hJ q hq).2.1;omega) hsize hbuf hphys hscale hn hL hT hK0 hK hlog
      hwidth' hpow' hM hN0 hR hN hN2 hN3
  obtain ⟨hs0,hsU,hsV,hspar,hsdy,hsc,hsm⟩:=hE s hsE
  refine ⟨s,G,hG,f,hs0,hspar,hNG,?_,hdis,hdiv,hfull⟩
  intro q hq
  have hqW:W≤q:=(hJ q (hG hq)).2.1.le
  have hlow:p^j*W*U≤p^j*(s*q):=by
    have hh:=Nat.mul_le_mul_left (p^j) (Nat.mul_le_mul hsU hqW)
    nlinarith only [hh]
  exact ⟨haU.trans_le hlow,hgood q hq⟩
#print axioms eventual_rough_physical_menu_avoid_layer_tag
end Erdos287
