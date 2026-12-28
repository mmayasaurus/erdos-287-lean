import RoughSupplyAssembly
import SmallPrimeRoughFamily
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem rough_linear_menu_parameters (M p j W Y U V D N K n L a:ℕ)
    (hp:p.Prime) (hj:0<j∧j≤Nat.log p M)
    (hW:1<W)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧(p=2∨s%2=0)∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:4*(V-U+1)≤D*E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hJne:∀ q∈J,q≠p)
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
  obtain ⟨e,T,H,he,hH,hdt,hYT,hwide,hhi,hsep,hroot,hroot',hT5⟩:=
    rough_window_parameters_bounded (p^j) W Y (by omega) hsize hbuf
  obtain ⟨hphys',hscale'⟩:=rough_window_physical_transfer M (p^j) W V U e H 80
    (by omega) hsep hroot' hscale hphys
  obtain ⟨k,z,b,hz,hk,hcount,hk32,hX,hK',hKT,hmargin⟩:=
    rough_ordinary_scale n L a D (V-U+1) K T hn hL (hT5.trans hT) hK0 hK hwidth
  obtain ⟨hP,hP',hQ,hQ'⟩:=rough_power_scale M K n (V-U+1) 80 320 D L a
    (by omega) hK hlog hpow hM
  exact rough_family_protected_linear M p j e W Y H T U V D N K k z b 80 320
    hp hj he hW J E hEn hUV hE hD hden hJ hJne hH hwide hhi hdt hYT hsep
    hphys' hz hk hcount hX hK' hKT hmargin (by decide) (by decide) hscale hscale' hP hP' hQ hQ'
    hN0 hNp

#print axioms rough_linear_menu_parameters
end Erdos287

namespace Erdos287
/-- The same fixed density works for p=2 using odd smooth
multipliers, and for odd p using even smooth multipliers. -/
theorem eventual_rough_eligible_supply_all (d:ℕ) (hd:2≤d):
    ∃ D:ℕ,0<D∧∀ᶠ V:ℕ in atTop,
      ∃ Y:ℕ,Y^d≤2^(d*(4*d*d))*V ∧
        ∀ U p:ℕ,0<U→U<V→V≤40*(V-U)→p.Prime→
        ∃ E:Finset ℕ,E.Nonempty∧4*(V-U+1)≤D*E.card∧
        (∀ s∈E,0<s∧U≤s∧s≤V∧(p=2∨s%2=0)∧s.Coprime p∧boundedPrimePowers s Y) := by
  classical
  obtain ⟨ρ,hρ,hsupply⟩:=eventual_general_root_buffer_supply d 40 hd (by decide)
  obtain ⟨D,hD⟩:=exists_nat_gt ((8:ℚ)/ρ)
  have hDpos:0<D:=by
    have h:(0:ℚ)<D:=(div_pos (by norm_num) hρ).trans hD
    exact_mod_cast h
  have hD':8≤ρ*D:=by
    have h:8<(D:ℚ)*ρ:=(div_lt_iff₀ hρ).mp hD
    linarith
  refine ⟨D,hDpos,?_⟩
  filter_upwards [hsupply] with V hV
  obtain ⟨Y,hY,hs⟩:=hV
  refine ⟨Y,hY,?_⟩
  intro U p hU hUV hw hp
  by_cases hp2:p=2
  · subst p
    let E:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
          (@Finset.filter ℕ (fun s=>s%2=1∧s.Coprime 3∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
           (Classical.decPred _) (Finset.Icc U V)))
    have hden:ρ*((V-U:ℕ):ℚ)≤E.card:=hs U 1 3 hU hUV.le hw (by decide) (by decide) (by decide)
    obtain ⟨hEn,hbudget⟩:=rough_supply_density_budget U V D ρ E hUV hρ hD' hden
    refine ⟨E,hEn,hbudget,?_⟩
    intro s hs
    obtain ⟨hs0,hpow⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
    obtain ⟨hI,hpar,hcop,hsmall⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs0
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hI
    have hsc:s.Coprime 2:=by
      apply Nat.Coprime.symm
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h=>by have :=Nat.mod_eq_zero_of_dvd h;omega)
    exact ⟨hU.trans_le hlo,hlo,hhi,Or.inl rfl,hsc,hpow⟩
  · let E:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
          (@Finset.filter ℕ (fun s=>s%2=0∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
           (Classical.decPred _) (Finset.Icc U V)))
    have hden:ρ*((V-U:ℕ):ℚ)≤E.card:=hs U 0 p hU hUV.le hw hp hp2 (by decide)
    obtain ⟨hEn,hbudget⟩:=rough_supply_density_budget U V D ρ E hUV hρ hD' hden
    refine ⟨E,hEn,hbudget,?_⟩
    intro s hs
    obtain ⟨hs0,hpow⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
    obtain ⟨hI,hpar,hcop,hsmall⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs0
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hI
    exact ⟨hU.trans_le hlo,hlo,hhi,Or.inr hpar,hcop,hpow⟩
#print axioms eventual_rough_eligible_supply_all
end Erdos287

namespace Erdos287
theorem eventual_rough_physical_linear_menu (d L c:ℕ) (hd:2≤d):
    ∃ D B0:ℕ,0<D∧
    ∀ M p j W a N K n:ℕ,∀ J:Finset ℕ,
    p.Prime→0<j→j≤Nat.log p M→16≤W→
    (∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧q≠p)→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*W)→
    100000*(W+1)≤(Nat.sqrt (p^j*W)).sqrt→
    (5*W)^d*(2^(d*(4*d*d))* (M/(p^j*W))) < (Nat.sqrt (p^j*W))^d→
    2≤n→L≤n→5*Nat.sqrt (p^j*W)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*W)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*W)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    2*N≤J.card→
    p≤N+1→
    ∃ s:ℕ,∃ G⊆J,∃ f:ℕ→ℕ,
      0<s∧(p=2∨s%2=0)∧N≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧(p^j*(s*q))%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  obtain ⟨D,hD,hSupply⟩:=eventual_rough_eligible_supply_all d hd
  rw [eventually_atTop] at hSupply
  obtain ⟨B0,hSupply⟩:=hSupply
  refine ⟨D,B0,hD,?_⟩
  intro M p j W a N K n J hp hj hjlog hW hJ ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hN0 hNp
  have hB1:1000≤M/(p^j*W):=(le_max_left _ _).trans hB
  obtain ⟨U,V,hU,hUV,hVwidth,hscale,haU,hphys,hwidth0⟩:=rough_physical_interval M (p^j) W a (pow_pos hp.pos _) hW hB1 ha
  have hVtop:B0≤V:=by
    have hB2:40*(B0+1)≤M/(p^j*W):=(le_max_right _ _).trans hB
    have hh:=hB2.trans hwidth0
    omega
  obtain ⟨Y,hY,hs⟩:=hSupply V hVtop
  obtain ⟨E,hEn,hden,hE⟩:=hs U p hU hUV hVwidth hp
  have hVle:V≤M/(p^j*W):=by
    have hA:0<p^j*W:=mul_pos (pow_pos hp.pos _) (by omega)
    apply (Nat.le_div_iff_mul_le hA).mpr
    have hmul:=Nat.mul_le_mul_right (p^j*V) (show W≤2*W+1 by omega)
    nlinarith only [hphys,hmul]
  have hbuf:5*Y*W<Nat.sqrt (p^j*W):=rough_smooth_buffer Y V (p^j) W d
    (2^(d*(4*d*d))) (by omega) hY
    (((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVle))).trans_lt hbuffer)
  have hwidth':n^(c+2+8*(648*D*(c+3)+44))≤V-U+1:=by omega
  have hpow':(256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3)≤V-U+1:=by
    have hh:=hpow.trans hwidth0
    omega
  obtain ⟨s,hsE,G,hG,f,hNG,hgood,hdis,hdiv,hfull⟩:=
    rough_linear_menu_parameters M p j W Y U V D N K n L c hp ⟨hj,hjlog⟩
      (by omega) J E hEn hUV.le hE hD hden
      (fun q hq=>by obtain ⟨h1,h2,h3,h4,h5⟩:=hJ q hq;exact ⟨h1,h2,h3,h4⟩)
      (fun q hq=>(hJ q hq).2.2.2.2) hsize hbuf hphys hscale hn hL hT hK0 hK hlog
      hwidth' hpow' hM hN0 hNp
  obtain ⟨hs0,hsU,hsV,hspar,hsc,hsm⟩:=hE s hsE
  refine ⟨s,G,hG,f,hs0,hspar,hNG,?_,hdis,hdiv,hfull⟩
  intro q hq
  have hqW:W≤q:=(hJ q (hG hq)).2.1.le
  have hlow:p^j*W*U≤p^j*(s*q):=by
    have hh:=Nat.mul_le_mul_left (p^j) (Nat.mul_le_mul hsU hqW)
    nlinarith only [hh]
  exact ⟨haU.trans_le hlow,hgood q hq⟩

#print axioms eventual_rough_physical_linear_menu
end Erdos287

namespace Erdos287
theorem eventual_rough_actual_linear_menu (d L c:ℕ) (hd:2≤d):
    ∃ D B0:ℕ,0<D∧∀ᶠ m:ℕ in atTop,
    ∀ M p j a K n:ℕ,
    p.Prime→0<j→j≤Nat.log p M→p≤m^9+1→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*m^10)→
    100000*(m^10+1)≤(Nat.sqrt (p^j*m^10)).sqrt→
    (5*m^10)^d*(2^(d*(4*d*d))* (M/(p^j*m^10))) < (Nat.sqrt (p^j*m^10))^d→
    2≤n→L≤n→5*Nat.sqrt (p^j*m^10)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*m^10)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*m^10)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    ∃ s:ℕ,∃ G⊆protectedHalfColumns p (m^10),∃ f:ℕ→ℕ,
      0<s∧(p=2∨s%2=0)∧m^9≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧(p^j*(s*q))%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  obtain ⟨D,B0,hD,hmenu⟩:=eventual_rough_physical_linear_menu d L c hd
  refine ⟨D,B0,hD,?_⟩
  have htop2:Tendsto (fun m:ℕ=>m^2) atTop atTop:=tendsto_pow_atTop (by decide)
  have htop10:Tendsto (fun m:ℕ=>m^10) atTop atTop:=tendsto_pow_atTop (by decide)
  filter_upwards [htop2.eventually eventual_log_column_scale,htop10.eventually eventual_protected_half_columns_count,
    eventually_ge_atTop (10000000:ℕ)] with m hlogscale hcard hm
  intro M p j a K n hp hj hjlog hNp ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM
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
    push_cast at hlogscale
    rw [←pow_mul,←Real.rpow_natCast_mul (by positivity :0≤(m:ℝ))] at hlogscale
    norm_num at hlogscale
    exact hlogscale
  have hmroot:(m:ℝ)^(1/2:ℝ) ≥ 0:=by positivity
  have hm10:10*(m:ℝ)^(1/2:ℝ)≤m:=by
    have hs:((m:ℝ)^(1/2:ℝ))^2=(m:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)];norm_num
    nlinarith only [hs,hmroot,hmR]
  have hcard':(m:ℝ)^10/(5*Real.log (2*(m:ℝ)^10))≤(J.card:ℝ):=by
    simpa [J] using hcard p
  have hN:(2:ℝ)*(m:ℝ)^9≤J.card:=by
    apply le_trans _ hcard'
    apply (le_div_iff₀ (by positivity)).mpr
    have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogscale' (by norm_num:0≤(10:ℝ))) (show (0:ℝ)≤(m:ℝ)^9 by positivity)
    have h2:=mul_le_mul_of_nonneg_right hm10 (show (0:ℝ)≤(m:ℝ)^9 by positivity)
    conv_rhs=>rw [show (m:ℝ)^10=(m:ℝ)^9*m by ring]
    nlinarith only [h,h2]
  have hN0:2*m^9≤J.card:=by exact_mod_cast hN
  exact hmenu M p j (m^10) a (m^9) K n J hp hj hjlog hW hgeom ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hN0 hNp

#print axioms eventual_rough_actual_linear_menu
end Erdos287
