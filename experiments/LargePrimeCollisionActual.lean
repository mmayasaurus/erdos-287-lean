import LargePrimeCollisionPhysical
import RoughAmbientPoly
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem eventual_rough_actual_menu_avoid_layer_collision_tag (d L c A depth u:ℕ) (hd:0<d) (hdepth:2≤depth) (hA:0<A) (hu:0<u):
    ∃ D B0:ℕ,0<D∧∀ᶠ r:ℕ in atTop,
    ∀ M p j e a K n B1 C1:ℕ,∀ S:Finset ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→2*((A*r)^u)^10≤p→Real.log (2*(p:ℝ))≤(((A*r)^u:ℕ):ℝ)^2→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*((A*r)^u)^10)→
    0<e→2^(4*r)≤M→M≤2^(4*d*r)→n=A*r→40*2^(2*r)≤M/(p^j*((A*r)^u)^10)→
    10000000*(((A*r)^u)^10+1)≤Nat.sqrt (p^j/2^e)→2^e≤p^j*((A*r)^u)^10/2^e→
    (5*((A*r)^u)^10)^depth*(2^(depth*(4*depth*depth)+depth)* (M/(p^j*((A*r)^u)^10))) < (2^e)^depth→
    2≤n→L≤n→5*(p^j*((A*r)^u)^10/2^e)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*((A*r)^u)^10)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*((A*r)^u)^10)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    (∀ x∈S,0<x∧x≤M∧x.divisors.card≤B1)→
    32000*2^e*S.card*B1≤p^j*C1→
    (∀ q∈protectedHalfColumns p (((A*r)^u)^10),(S.filter (fun x=>p^j*q∣x)).card≤C1)→
    40*D*C1≤M/(p^j*((A*r)^u)^10)→
    ∃ s:ℕ,∃ G⊆protectedHalfColumns p (((A*r)^u)^10),∃ f:ℕ→ℕ,
      0<s∧s%2=0∧((A*r)^u)^9≤G.card∧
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
  obtain ⟨D,B0,hD,hmenu⟩:=eventual_rough_physical_menu_avoid_layer_collision_tag d L c A depth hd hdepth
  refine ⟨D,B0,hD,?_⟩
  have htop:Tendsto (fun r:ℕ=>(A*r)^u) atTop atTop:=by
    have hh:Tendsto (fun r:ℕ=>A*r) atTop atTop:=by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop k] with r hr
      exact hr.trans (by simpa using Nat.mul_le_mul_right r (show 1≤A by omega))
    exact (tendsto_pow_atTop hu.ne').comp hh

  filter_upwards [hmenu,htop.eventually eventual_rough_fourier_columns,htop.eventually (eventually_ge_atTop (2:ℕ))] with r hmenu hm hm2
  let m:=(A*r)^u
  intro M p j e a K n B1 C1 S hp hp2 hj hjlog hwp hlogp ha hB he hMlo hMhi hnA hWide hsize hdt hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hSpos hSbudget hSactive hS
  obtain ⟨hJ,hN0,hR,hN,hN2,hN3⟩:=hm p hp hwp hlogp
  have hW:16≤m^10:=(show 16≤2^10 by decide).trans (Nat.pow_le_pow_left hm2 _)
  exact hmenu M p j (m^10) e a (m^9) (2*m^2) K n B1 C1 (protectedHalfColumns p (m^10)) S
    hp hp2 hj hjlog hW hwp hJ ha hB he hMlo hMhi hnA hWide hsize hdt hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hSpos hSbudget hSactive hS
    hN0 hR hN hN2 hN3
#print axioms eventual_rough_actual_menu_avoid_layer_collision_tag
end Erdos287
