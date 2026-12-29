import LargePrimeCollisionParameters
import VariableWideContact
import ExactTaggedEligibleSupply
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem eventual_rough_physical_menu_avoid_layer_collision_tag (d L c A depth:ℕ) (hd:0<d) (hdepth:2≤depth):
    ∃ D B0:ℕ,0<D∧
    ∀ᶠ r:ℕ in atTop,∀ M p j W e a N R K n B1 C1:ℕ,∀ J S:Finset ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→16≤W→2*W≤p→
    (∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧q≠p)→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*W)→
    0<e→2^(4*r)≤M→M≤2^(4*d*r)→n=A*r→40*2^(2*r)≤M/(p^j*W)→
    10000000*(W+1)≤Nat.sqrt (p^j/2^e)→2^e≤p^j*W/2^e→
    (5*W)^depth*(2^(depth*(4*depth*depth)+depth)* (M/(p^j*W))) < (2^e)^depth→
    2≤n→L≤n→5*(p^j*W/2^e)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*W)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*W)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    (∀ x∈S,0<x∧x≤M∧x.divisors.card≤B1)→
    32000*2^e*S.card*B1≤p^j*C1→
    (∀ q∈J,(S.filter (fun x=>p^j*q∣x)).card≤C1)→
    40*D*C1≤M/(p^j*W)→
    2*N≤J.card→
    Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W→
    2*Real.log (2*(p:ℝ))≤(N:ℝ)→
    28*(R:ℝ)<N→
    128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3→
    ∃ s:ℕ,∃ G⊆J,∃ f:ℕ→ℕ,
      0<s∧s%2=0∧N≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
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
  obtain ⟨D0,hD0,hSupply⟩:=eventual_rough_tagged_eligible_supply depth hdepth
  rw [eventually_atTop] at hSupply
  obtain ⟨B0,hSupply⟩:=hSupply
  let D:=2*D0
  have hD:0<D:=by dsimp [D];omega
  refine ⟨D,B0,hD,?_⟩
  filter_upwards [eventual_variable_tag_contact_loss_wide d (L*A^c) c 80 D hd (by decide)] with r hcontact
  intro M p j W e a N R K n B1 C1 J S hp hp2 hj hjlog hW hwp hJ ha hB he hMlo hMhi hnA hwideexp hsize hdt hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hSpos hSbudget hSactive hS hN0 hR hN hN2 hN3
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
  have hS':8*C1≤E.card:=by
    have hh:=hS.trans hwidth0
    have hSS:D*C1≤V-U+1:=by nlinarith only [hh]
    have hmul:D*(8*C1)≤D*E.card:=by nlinarith only [hSS,hden]
    exact Nat.le_of_mul_le_mul_left hmul hD
  have hVle:V≤M/(p^j*W):=by
    have hA:0<p^j*W:=mul_pos (pow_pos hp.pos _) (by omega)
    apply (Nat.le_div_iff_mul_le hA).mpr
    have hmul:=Nat.mul_le_mul_right (p^j*V) (show W≤2*W+1 by omega)
    nlinarith only [hphys,hmul]
  have hbuf:5*Y*W<2^e:=by
    by_contra! h
    have hh:=Nat.pow_le_pow_left h depth
    have hh':(5*Y*W)^depth≤(5*W)^depth*(2^(depth*(4*depth*depth)+depth)*V):=by
      rw [show 5*Y*W=(5*W)*Y by ring,mul_pow]
      exact Nat.mul_le_mul_left _ hY
    exact (not_le_of_gt hbuffer) (hh.trans (hh'.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVle))))
  have hWexp:2^(2*r)≤V-U+1:=Nat.le_of_mul_le_mul_left (hwideexp.trans hwidth0) (by decide)
  have hKnew:K≤L*A^c*r^c:=by rw [hnA,mul_pow] at hK;simpa [mul_assoc] using hK
  have hc:∀ t k z b T:ℕ,0<t→Odd t→t≤T→
      (∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)→p^j*W<2^e*t→2^e*t≤M→
      16≤z→2*z≤k→16*t.primeFactors.card≤2^z→
      2^(8*k)≤(V-U+1)/K+1→K≤2^b→K≤V-U+1→132*D*(b+2)≤k→
      D*(properNeighborBad (2^e*t) U V M K∪ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1:=by
    intro t k z b T ht hto htT hcost hlow hAM hz hk hcount hX hK' hKT hmargin
    have hscale':M≤80*(2^e*t)*(V-U+1):=hscale.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 80 hlow.le))
    exact hcontact M t e U V K k z b hMlo hMhi ht hto hUV.le hAM hKnew hWexp hscale' hcost hz hk hcount hX hK' hKT hmargin
  have hwidth':n^(c+2+8*(648*D*(c+3)+44))≤V-U+1:=by omega
  have hpow':(256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3)≤V-U+1:=by
    have hh:=hpow.trans hwidth0
    omega
  obtain ⟨s,hsE,G,hG,f,hNG,hgood,hdis,hdiv,hfull⟩:=
    rough_protected_menu_parameters_avoid_layer_collision_tag M p j W Y e U V D N R K n L c B1 C1 hp hp2 ⟨hj,hjlog⟩
      (by omega) hwp J E hEn hUV.le hE hD hden S hSpos hSbudget hSactive hS'
      (fun q hq=>by obtain ⟨h1,h2,h3,h4,h5⟩:=hJ q hq;exact ⟨h1,h2,h3,h4⟩)
      (fun q hq=>(hJ q hq).2.2.2.2) (fun q hq=>by have :=(hJ q hq).2.1;omega) he hsize hdt hbuf hphys hscale hn hL hT hK0 hK hlog
      hwidth' hpow' hM hc hN0 hR hN hN2 hN3
  obtain ⟨hs0,hsU,hsV,hspar,hsdy,hsc,hsm⟩:=hE s hsE
  refine ⟨s,G,hG,f,hs0,hspar,hNG,?_,hdis,hdiv,hfull⟩
  intro q hq
  have hqW:W≤q:=(hJ q (hG hq)).2.1.le
  have hlow:p^j*W*U≤p^j*(s*q):=by
    have hh:=Nat.mul_le_mul_left (p^j) (Nat.mul_le_mul hsU hqW)
    nlinarith only [hh]
  exact ⟨haU.trans_le hlow,hgood q hq⟩
#print axioms eventual_rough_physical_menu_avoid_layer_collision_tag
end Erdos287
