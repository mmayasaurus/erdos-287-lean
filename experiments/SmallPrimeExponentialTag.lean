import RoughExponentialWidth
import RoughAmbientRoots
import RoughAmbientBufferTag
import RoughAmbientLog
import RoughAmbientPoly
import SmallPrimeActualTag
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
theorem eventual_rough_ambient_linear_wide_menu_avoid_exp_layer_tag (d e f g L c B b h:ℕ)
    (he:0<e) (hfg:h+f+1≤g):
    ∀ᶠ r:ℕ in atTop,∀ M p j a K:ℕ,∀ S:Finset ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→
    p≤((4*d+4)*r)^18+1→5*a≤2*M→
    2^(4*g*r)≤M→M≤2^(4*d*r)→
    2^(4*e*r)≤p^j→p^j≤2^(4*f*r)→
    0<K→K≤L*((4*d+4)*r)^c→(S.filter (fun x=>x.factorization 2=1∨x.factorization 2=Nat.log 2 (Nat.sqrt (p^j*(((4*d+4)*r)^20)))+1)).card≤2^(4*h*r)*B*((4*d+4)*r)^b→
    ∃ s:ℕ,∃ G⊆protectedHalfColumns p (((4*d+4)*r)^20),∃ f:ℕ→ℕ,
      0<s∧s%2=0∧((4*d+4)*r)^18≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
        (p^j*(s*q)).factorization 2=1∧(f q).factorization 2=Nat.log 2 (Nat.sqrt (p^j*(((4*d+4)*r)^20)))+1∧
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
  let depth:=2*d+2
  obtain ⟨D,B0,hD,hmenu⟩:=eventual_rough_actual_linear_menu_avoid_layer_tag depth L c (by dsimp [depth];omega)
  have hA:0<A:=by dsimp [A];positivity
  have htop:Tendsto (fun r:ℕ=>A*r) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with r hr
    exact hr.trans (by simpa using Nat.mul_le_mul_right r (show 1≤A by omega))
  have htop2:Tendsto (fun r:ℕ=>(A*r)^2) atTop atTop:=(tendsto_pow_atTop (by decide:2≠0)).comp htop
  let C:=256*320*D^2*L^2+16*D*L+16*80*D*L
  filter_upwards [htop2.eventually hmenu,eventual_scaled_poly A 20 1,
    eventual_scaled_poly A 20 200000,
    eventual_scaled_poly A (20*depth) (5^depth*2^(depth*(4*depth*depth)+depth)),
    eventual_scaled_poly 1 0 (max 1000 (40*(B0+1))),
    eventual_scaled_poly A (c+2+8*(648*D*(c+3)+44)) 40,
    eventual_scaled_poly A (2*c+4) (40*(C+16*D*L)),
    eventual_scaled_poly A (c+3) (16*80*D*L),
    eventual_scaled_poly A b (40*D*B),eventually_ge_atTop (max 2 L)] with r hm hW hsize hsmall hB hwidth hpow hM' hSbudget hr
  intro M p j a K S hp hp2 hj hjlog hNp ha hMlo hM hi hlo hK0 hK hS
  let n:=A*r
  let W:=n^20
  have hr0:0<r:=by omega
  have hn:2≤n:=by dsimp [n];exact (show 2≤r by omega).trans (by simpa using Nat.mul_le_mul_right r (show 1≤A by omega))
  have hL:L≤n:=by dsimp [n];exact ((le_max_right _ _).trans hr).trans (by simpa using Nat.mul_le_mul_right r (show 1≤A by omega))
  have hg:0<g:=by omega
  have hW0:0<W:=pow_pos (by omega) _
  have hQ0:0<p^j:=pow_pos hp.pos _
  have hW':W≤2^r:=by simpa [W,n] using hW
  have hw:=rough_ambient_width M (p^j) W r f g (by omega) hlo hW' hMlo (mul_pos hQ0 hW0)
  have hs:=rough_ambient_roots M (p^j) W r e g he hg hW0 hi hMlo
  have hQW:p^j*W≤M:=by
    have h:0<M/(p^j*W):=(pow_pos (by decide:0<2) _).trans_le hw
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (p^j*W) (show 1≤M/(p^j*W) by omega)).trans (Nat.mul_div_le M (p^j*W))
  have hlog:=rough_ambient_log_bound M (p^j) W r d hr0 hM hQW
  have hb:max 1000 (40*(B0+1))≤M/(p^j*W):=by simpa using hB.trans hw
  have hsize':100000*(W+1)≤(Nat.sqrt (p^j*W)).sqrt:=by
    have h:100000*(W+1)≤200000*W:=by omega
    have hb:200000*W≤2^r:=by simpa [W,n] using hsize
    exact h.trans (hb.trans hs.1)
  have hs':(5*W)^depth*2^(depth*(4*depth*depth)+depth)≤2^r:=by
    calc
      _=5^depth*(A*r)^(20*depth)*2^(depth*(4*depth*depth)+depth):=by
        change (5*n^20)^depth*2^(depth*(4*depth*depth)+depth)=5^depth*n^(20*depth)*2^(depth*(4*depth*depth)+depth)
        rw [mul_pow 5 (n^20) depth,←pow_mul n 20 depth]
      _=(5^depth*2^(depth*(4*depth*depth)+depth))*(A*r)^(20*depth):=by ring
      _≤_:=hsmall
  have hbuf:=rough_ambient_buffer_tag M (p^j) W r e d g he hW0 hg hr0 hi hMlo hM hs'
  have hpow':40*(C*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*W):=by
    have hle:n^(c+3)≤n^(2*c+4):=Nat.pow_le_pow_right (by omega) (by omega)
    have hmul:=Nat.mul_le_mul_left (16*D*L) hle
    have hh:40*(C*n^(2*c+4)+16*D*L*n^(c+3))≤40*(C+16*D*L)*n^(2*c+4):=by nlinarith only [hmul]
    exact hh.trans (hpow.trans hw)
  have hpw:(n^2)^10=n^20:=(pow_mul n 2 10).symm
  have hpN:(n^2)^9=n^18:=(pow_mul n 2 9).symm
  simp only [show A*r=n from rfl,hpw,hpN] at hm
  let S':=S.filter (fun x=>x.factorization 2=1∨x.factorization 2=Nat.log 2 (Nat.sqrt (p^j*W))+1)
  have hS':40*D*S'.card≤M/(p^j*W):=by
    have hS0:S'.card≤2^(4*h*r)*B*n^b:=hS
    have h1:=Nat.mul_le_mul_left (40*D) hS0
    have h2:40*D*S'.card≤2^(4*h*r)*((40*D*B)*n^b):=by
      convert h1 using 1 <;> ring
    have h3:40*D*S'.card≤2^(4*h*r)*2^r:=h2.trans (Nat.mul_le_mul_left _ hSbudget)
    have h4:2^(4*h*r)*2^r≤2^((4*h+2)*r):=by
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only
    exact h3.trans (h4.trans (rough_exponential_width M (p^j) W r f g h hfg hlo hW' hMlo (mul_pos hQ0 hW0)))
  exact hm M p j a K n S hp hp2 hj hjlog hNp ha hb hsize' hbuf hn hL hlog.2 hK0 hK hlog.1
    (hwidth.trans hw) hpow' (hM'.trans hs.2.2) hS'

#print axioms eventual_rough_ambient_linear_wide_menu_avoid_exp_layer_tag
end Erdos287
