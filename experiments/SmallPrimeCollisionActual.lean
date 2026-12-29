import SmallPrimeCollisionPhysical
import RoughAmbientPoly
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem eventual_rough_actual_linear_menu_avoid_layer_collision_tag (d L c A depth u:ℕ) (hd:0<d) (hdepth:2≤depth) (hA:0<A) (hu:0<u):
    ∃ D B0:ℕ,0<D∧∀ᶠ r:ℕ in atTop,
    ∀ M p j e a K n B1 C1:ℕ,∀ S:Finset ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→p≤((A*r)^u)^9+1→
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
  obtain ⟨D,B0,hD,hmenu⟩:=eventual_rough_physical_linear_menu_avoid_layer_collision_tag d L c A depth hd hdepth
  refine ⟨D,B0,hD,?_⟩
  have htop:Tendsto (fun r:ℕ=>(A*r)^u) atTop atTop:=by
    have hh:Tendsto (fun r:ℕ=>A*r) atTop atTop:=by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop k] with r hr
      exact hr.trans (by simpa using Nat.mul_le_mul_right r (show 1≤A by omega))
    exact (tendsto_pow_atTop hu.ne').comp hh

  have htop2:Tendsto (fun m:ℕ=>m^2) atTop atTop:=tendsto_pow_atTop (by decide)
  have htop10:Tendsto (fun m:ℕ=>m^10) atTop atTop:=tendsto_pow_atTop (by decide)
  filter_upwards [hmenu,htop.eventually (htop2.eventually eventual_log_column_scale),htop.eventually (htop10.eventually eventual_protected_half_columns_count),
    htop.eventually (eventually_ge_atTop (10000000:ℕ))] with r hmenu hlogscale hcard hm
  let m:=(A*r)^u
  intro M p j e a K n B1 C1 S hp hp2 hj hjlog hNp ha hB he hMlo hMhi hnA hWide hsize hdt hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hSpos hSbudget hSactive hS
  let J:=protectedHalfColumns p (m^10)
  have hmR:(10000000:ℝ)≤m:=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by linarith
  have hW:16≤m^10:=(show 16≤2^10 by decide).trans (Nat.pow_le_pow_left (show 2≤m by omega) _)
  have hgeom:∀ q∈J,q.Prime∧m^10<q∧q≤2*m^10∧q.Coprime p∧q≠p:=by
    intro q hq
    obtain ⟨h1,h2,h3,h4,h5⟩:=protected_half_columns_geometry p (m^10) (by omega) q hq
    exact ⟨h1,h4,h5,(Nat.coprime_primes h1 hp).mpr h3,h3⟩
  have hWpositive:0<Real.log (2*(m:ℝ)^10):=Real.log_pos (by
    have h:=one_le_pow₀ (n:=10) hm1
    linarith)
  have hlogscale':Real.log (2*(m:ℝ)^10)≤(m:ℝ)^(1/2:ℝ):=by
    change Real.log (2*((m^2:ℕ):ℝ)^5)≤((m^2:ℕ):ℝ)^(1/4:ℝ) at hlogscale
    push_cast at hlogscale
    rw [←pow_mul,←Real.rpow_natCast_mul (by positivity :0≤(m:ℝ))] at hlogscale
    norm_num at hlogscale
    exact hlogscale
  have hmroot:(m:ℝ)^(1/2:ℝ) ≥ 0:=by positivity
  have hm10:10*(m:ℝ)^(1/2:ℝ)≤m:=by
    have hs:((m:ℝ)^(1/2:ℝ))^2=(m:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)];norm_num
    nlinarith only [hs,hmroot,hmR]
  have hcard':(m:ℝ)^10/(5*Real.log (2*(m:ℝ)^10))≤(J.card:ℝ):=by
    simpa [J,m] using hcard p
  have hN:(2:ℝ)*(m:ℝ)^9≤J.card:=by
    apply le_trans _ hcard'
    apply (le_div_iff₀ (by positivity)).mpr
    have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogscale' (by norm_num:0≤(10:ℝ))) (show (0:ℝ)≤(m:ℝ)^9 by positivity)
    have h2:=mul_le_mul_of_nonneg_right hm10 (show (0:ℝ)≤(m:ℝ)^9 by positivity)
    conv_rhs=>rw [show (m:ℝ)^10=(m:ℝ)^9*m by ring]
    nlinarith only [h,h2]
  have hN0:2*m^9≤J.card:=by exact_mod_cast hN
  exact hmenu M p j (m^10) e a (m^9) K n B1 C1 J S hp hp2 hj hjlog hW hgeom ha hB he hMlo hMhi hnA hWide hsize hdt hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hSpos hSbudget hSactive hS hN0 hNp

#print axioms eventual_rough_actual_linear_menu_avoid_layer_collision_tag
end Erdos287
