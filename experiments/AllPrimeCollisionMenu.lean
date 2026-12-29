import SmallPrimeCollisionAllScale
import LargePrimeCollisionScale
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
theorem eventual_rough_ambient_all_menu_collision (d e f g L c B b:ℕ)
    (hd:0<d) (he:0<e) (hfg:f<g):
    ∀ᶠ r:ℕ in atTop,∀ M p j a K:ℕ,∀ S:Finset ℕ,
    p.Prime→0<j→j≤Nat.log p M→
    5*a≤2*M→
    2^(4*g*r)≤M→M≤2^(4*d*r)→
    2^(4*e*r)≤p^j→p^j≤2^(4*f*r)→
    0<K→K≤L*((4*d+4)*r)^c→(∀ x∈S,0<x∧x≤M)→
    S.card≤p^j*B*((4*d+4)*r)^b→
    (∀ W:ℕ,(W=((4*d+4)*r)^10∨W=((4*d+4)*r)^20)→
      ∀ q∈protectedHalfColumns p W,(S.filter (fun x=>p^j*q∣x)).card≤2^(3*r))→
    ∃ W:ℕ, (W=((4*d+4)*r)^10∨W=((4*d+4)*r)^20)∧
    ∃ s:ℕ,∃ G⊆protectedHalfColumns p W,∃ f:ℕ→ℕ,
      0<s∧(p=2∨s%2=0)∧((4*d+4)*r)^9≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
        (∀ r:ℕ,r.Prime → r ≠ p → r^((p^j*(s*q)).factorization r)<p^j)∧
        f q<p^j*(s*q)+p^j*s∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧(p^j*(s*q))%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  let A:=4*d+4
  have hA:1≤A:=by dsimp [A];omega
  filter_upwards [eventual_rough_ambient_linear_wide_menu_avoid_exp_layer_collision_all d e f g L c B b hd he hfg,
    eventual_rough_ambient_menu_avoid_exp_layer_collision_tag d e f g L c B b hd he hfg,eventually_ge_atTop (2:ℕ)] with r hsmall hlarge hr
  intro M p j a K S hp hj hjlog ha hMlo hM hi hlo hK0 hK hSpos hSbud hS
  let n:=A*r
  have hn:2≤n:=hr.trans (by simpa [n] using Nat.mul_le_mul_right r hA)
  have hpow:n^9≤n^18:=Nat.pow_le_pow_right (by omega) (by decide)
  by_cases h:p≤n^18+1
  · obtain ⟨s,G,hG,t,hs,hpar,hcard,hgeom,hdisj,hdiv,hcover⟩:=
      hsmall M p j a K S hp hj hjlog h ha hMlo hM hi hlo hK0 hK hSpos hSbud (hS (n^20) (Or.inr rfl))
    exact ⟨n^20,Or.inr rfl,s,G,hG,t,hs,hpar,hpow.trans hcard,hgeom,hdisj,hdiv,hcover⟩
  · have hh:2*n^10≤n^18:=by
      have hm:2≤n^8:=hn.trans (by simpa using Nat.pow_le_pow_right (show 0<n by omega) (show 1≤8 by decide))
      calc
        _≤n^8*n^10:=Nat.mul_le_mul_right _ hm
        _=n^18:=by rw [←pow_add]
    have hp2:p≠2:=by
      have hn18:2≤n^18:=hn.trans (by simpa using Nat.pow_le_pow_right (show 0<n by omega) (show 1≤18 by decide))
      omega
    have hbig:2*n^10≤p:=by omega
    obtain ⟨s,G,hG,t,hs,hpar,hcard,hgeom,hdisj,hdiv,hcover⟩:=
      hlarge M p j a K S hp hp2 hj hjlog hbig ha hMlo hM hi hlo hK0 hK hSpos hSbud (hS (n^10) (Or.inl rfl))
    refine ⟨n^10,Or.inl rfl,s,G,hG,t,hs,Or.inr hpar,hcard,?_,hdisj,hdiv,hcover⟩
    intro q hq
    obtain ⟨h1,hA,hB,hV,htag1,htag2,hmax,hgap,h2,h3,h4,h5,h6⟩:=hgeom q hq
    refine ⟨h1,hA,hB,hV,hmax,hgap,h2,h3,h4,?_,h5,h6⟩
    simp [Nat.mul_mod, hpar]

#print axioms eventual_rough_ambient_all_menu_collision
end Erdos287
