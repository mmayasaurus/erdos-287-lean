import ProtectedPrimeTargetCoverage
import RoughUniformGeometry
import GeneralLayerBuffer
open scoped BigOperators
open Filter
open scoped Topology
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
theorem rough_window_parameters_bounded (Q W Y:ℕ)
    (hW:0<W)
    (hsize:100000*(W+1)≤(Nat.sqrt (Q*W)).sqrt)
    (hbuf:5*Y*W<Nat.sqrt (Q*W)):
    ∃ e T H:ℕ,0<e∧0<H∧2^e≤T∧Y*T<Q∧
       8*(2*T.sqrt+1)≤H∧Q*(2*W)/2^e+210*H+1≤T∧
       2*(2^e*(210*H+1))<Q∧
       2^e≤Nat.sqrt (Q*W)∧Q*W<4*(2^e)^2∧T≤5*Nat.sqrt (Q*W) := by
  let X:=Nat.sqrt (Q*W)
  let Z:=X.sqrt
  let e:=Nat.log 2 X
  let H:=100*(Z+1)
  let T:=4*X+210*H+10
  have hZ:100000*(W+1)≤Z:=hsize
  have hZsq:Z^2≤X:=by simpa [Z,pow_two] using Nat.sqrt_le X
  have hXsq:X^2≤Q*W:=by simpa [X,pow_two] using Nat.sqrt_le (Q*W)
  have hX:4≤X:=by nlinarith only [hZsq,hZ]
  have hX0:0<X:=by omega
  have he:0<e:=Nat.le_log_of_pow_le (by decide:1<2) (show 2^1≤X by simpa using (show 2≤X by omega))
  have hd:2^e≤X:=Nat.pow_log_le_self _ hX0.ne'
  have hd0:0<2^e:=pow_pos (by decide) _
  have hdhi:X<2*2^e:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide:1<2) X
    rw [pow_succ,Nat.mul_comm] at hh
    exact hh
  have hXsq':Q*W<(X+1)^2:=Nat.sqrt_lt'.mp (by dsimp [X];omega)
  have hQW:Q*W<4*(2^e)^2:=by
    have hs:(X+1)^2≤(2*2^e)^2:=Nat.pow_le_pow_left (by omega) _
    exact hXsq'.trans_le (by convert hs using 1 <;> ring)
  have hT: T≤5*X:=by
    dsimp [T,H]
    nlinarith only [hZsq,hZ]
  have hwide:8*(2*T.sqrt+1)≤H:=by
    have hZhi:X<(Z+1)^2:=Nat.sqrt_lt'.mp (by dsimp [Z];omega)
    have hT2:T<(3*(Z+1))^2:=by nlinarith only [hZhi,hT]
    have hs:T.sqrt<3*(Z+1):=Nat.sqrt_lt'.mpr hT2
    dsimp [H]
    omega
  have hbuf':Y*T<Q:=by
    have h1:5*Y*W<X:=hbuf
    have h2:(5*Y*W)*X<X^2:=by
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_right h1 hX0
    have h3:(Y*T)*W≤(5*Y*W)*X:=by
      have hm:=Nat.mul_le_mul_left (Y*W) hT
      nlinarith only [hm]
    exact Nat.lt_of_mul_lt_mul_right (h3.trans_lt (h2.trans_le hXsq))
  have hsep:2*(2^e*(210*H+1))<Q:=by
    have hz0:0<Z:=by omega
    have h2:2*(210*H+1)*W<Z^2:=by
      dsimp [H]
      nlinarith only [hZ,Nat.mul_le_mul_right Z hZ,hW]
    have h3:2*(210*H+1)*W<X:=h2.trans_le hZsq
    have h4:(2*(210*H+1)*W)*X<X^2:=by
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_right h3 hX0
    have h5:2*(2^e*(210*H+1))*W≤(2*(210*H+1)*W)*X:=by
      have hh:=Nat.mul_le_mul_left (2*(210*H+1)*W) hd
      nlinarith only [hh]
    exact Nat.lt_of_mul_lt_mul_right (h5.trans_lt (h4.trans_le hXsq))
  have hc:Q*(2*W)<(4*X+8)*2^e:=by
    have h1:2*(Q*W)<2*(X+1)^2:=Nat.mul_lt_mul_of_pos_left hXsq' (by decide)
    have h2:2*(X+1)^2≤(4*X+8)*2^e:=by
      have hh:=Nat.mul_le_mul_left (2*X+4) (show X+1≤2*2^e by omega)
      nlinarith only [hh]
    nlinarith only [h1,h2]
  have hc':Q*(2*W)/2^e<4*X+8:=(Nat.div_lt_iff_lt_mul hd0).2 hc
  have hH:0<H:=by dsimp [H];positivity
  have hdT:2^e≤T:=by dsimp [T];omega
  have hhi:Q*(2*W)/2^e+210*H+1≤T:=by
    change Q*(2*W)/2^e+210*H+1≤4*X+210*H+10
    have hh:Q*(2*W)/2^e≤4*X+9:=hc'.le.trans (by omega)
    calc
      _≤(4*X+9)+210*H+1:=Nat.add_le_add_right (Nat.add_le_add_right hh _) _
      _=_:=by ring
  exact ⟨e,T,H,he,hH,hdT,hbuf',hwide,hhi,hsep,hd,hQW,hT⟩

#print axioms rough_window_parameters_bounded

/-- Croot-style smooth supply fits the square-root partner buffer
if the root-depth-adjusted numerator is smaller than the layer. -/
theorem rough_smooth_buffer (Y V Q W d F:ℕ)
    (hd:0<d) (hY:Y^d≤F*V)
    (hgap:(5*W)^d*(F*V)<(Nat.sqrt (Q*W))^d):
    5*Y*W<Nat.sqrt (Q*W) := by
  by_contra! h
  have hh:=Nat.pow_le_pow_left h d
  have hh':(5*Y*W)^d≤(5*W)^d*(F*V):=by
    rw [show 5*Y*W=(5*W)*Y by ring,mul_pow]
    exact Nat.mul_le_mul_left _ hY
  exact (not_le_of_gt hgap) (hh.trans hh')

/-- A fixed positive density supplies the integer loss budget.
The full eligible multiplier set need not be enumerated. -/
theorem rough_supply_density_budget (U V D:ℕ) (ρ:ℚ) (E:Finset ℕ)
    (hUV:U<V) (hρ:0<ρ) (hD:8≤ρ*D)
    (hden:ρ*((V-U:ℕ):ℚ)≤E.card):
    E.Nonempty∧4*(V-U+1)≤D*E.card := by
  have hw:0<V-U:=by omega
  have hwR:0<((V-U:ℕ):ℚ):=by exact_mod_cast hw
  have hpos:(0:ℚ)<E.card:=(mul_pos hρ hwR).trans_le hden
  have hne:0<E.card:=by exact_mod_cast hpos
  have h1:=mul_le_mul_of_nonneg_right hD hwR.le
  have h2:=mul_le_mul_of_nonneg_right hden (show (0:ℚ)≤D by positivity)
  have h3:(8:ℚ)*((V-U:ℕ):ℚ)≤(D:ℚ)*E.card:=by nlinarith only [h1,h2]
  have h4:8*(V-U)≤D*E.card:=by exact_mod_cast h3
  exact ⟨Finset.card_pos.mp hne,by omega⟩

#print axioms rough_smooth_buffer
#print axioms rough_supply_density_budget
end Erdos287

namespace Erdos287
/-- All individual window and sieve parameters are now generated from
one physical interval and explicit polynomial growth inequalities. -/
theorem rough_protected_menu_parameters (M p j W Y U V D N R K n L a:ℕ)
    (hp:p.Prime) (hj:0<j∧j≤Nat.log p M)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.Coprime p∧boundedPrimePowers s Y)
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
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ→ℕ,
      N≤G.card∧
      (∀ q∈G,p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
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
  exact rough_family_protected_fourier M p j e W Y H T U V D N R K k z b 80 320
    hp hj he hW hwp J E hEn hUV hE hD hden hJ hJne hH hwide hhi hdt hYT hsep
    hphys' hz hk hcount hX hK' hKT hmargin (by decide) (by decide) hscale hscale' hP hP' hQ hQ'
    hN0 hR hN hN2 hN3
#print axioms rough_protected_menu_parameters
end Erdos287

namespace Erdos287
/-- Uniform smooth-density supply in each physical multiplier band.
The even multiplier is coprime to the prescribed odd active prime. -/
theorem eventual_rough_eligible_supply (d:ℕ) (hd:2≤d):
    ∃ D:ℕ,0<D∧∀ᶠ V:ℕ in atTop,
      ∃ Y:ℕ,Y^d≤2^(d*(4*d*d))*V ∧
        ∀ U p:ℕ,0<U→U<V→V≤40*(V-U)→p.Prime→p≠2→
        ∃ E:Finset ℕ,E.Nonempty∧4*(V-U+1)≤D*E.card∧
        (∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.Coprime p∧boundedPrimePowers s Y) := by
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
  intro U p hU hUV hw hp hp2
  let E:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=0∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc U V)))
  have hden:ρ*((V-U:ℕ):ℚ)≤E.card:=hs U 0 p hU hUV.le hw hp hp2 (by decide)
  obtain ⟨hEn,hbudget⟩:=rough_supply_density_budget U V D ρ E hUV hρ hD' hden
  refine ⟨E,hEn,hbudget,?_⟩
  intro s hs
  obtain ⟨hs0,hpow⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
  obtain ⟨hI,hpar,hcop,hsmall⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs0
  obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hI
  exact ⟨hU.trans_le hlo,hlo,hhi,hpar,hcop,hpow⟩
#print axioms eventual_rough_eligible_supply
end Erdos287

namespace Erdos287
/-- With a smooth-root supply depth d fixed, sufficiently large
physical bands automatically supply the eligible multiplier set.
This uses actual interval placement and supplies all local parameters,
rather than assuming the modular repair family. -/
theorem eventual_rough_physical_menu (d L c:ℕ) (hd:2≤d):
    ∃ D B0:ℕ,0<D∧
    ∀ M p j W a N R K n:ℕ,∀ J:Finset ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→16≤W→2*W≤p→
    (∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧q≠p)→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*W)→
    100000*(W+1)≤(Nat.sqrt (p^j*W)).sqrt→
    (5*W)^d*(2^(d*(4*d*d))* (M/(p^j*W))) < (Nat.sqrt (p^j*W))^d→
    2≤n→L≤n→5*Nat.sqrt (p^j*W)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*W)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*W)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    2*N≤J.card→
    Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W→
    2*Real.log (2*(p:ℝ))≤(N:ℝ)→
    28*(R:ℝ)<N→
    128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3→
    ∃ s:ℕ,∃ G⊆J,∃ f:ℕ→ℕ,
      0<s∧s%2=0∧N≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  obtain ⟨D,hD,hSupply⟩:=eventual_rough_eligible_supply d hd
  rw [eventually_atTop] at hSupply
  obtain ⟨B0,hSupply⟩:=hSupply
  refine ⟨D,B0,hD,?_⟩
  intro M p j W a N R K n J hp hp2 hj hjlog hW hwp hJ ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM hN0 hR hN hN2 hN3
  have hB1:1000≤M/(p^j*W):=(le_max_left _ _).trans hB
  obtain ⟨U,V,hU,hUV,hVwidth,hscale,haU,hphys,hwidth0⟩:=rough_physical_interval M (p^j) W a (pow_pos hp.pos _) hW hB1 ha
  have hVtop:B0≤V:=by
    have hB2:40*(B0+1)≤M/(p^j*W):=(le_max_right _ _).trans hB
    have hh:=hB2.trans hwidth0
    omega
  obtain ⟨Y,hY,hs⟩:=hSupply V hVtop
  obtain ⟨E,hEn,hden,hE⟩:=hs U p hU hUV hVwidth hp hp2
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
    rough_protected_menu_parameters M p j W Y U V D N R K n L c hp ⟨hj,hjlog⟩
      (by omega) hwp J E hEn hUV.le hE hD hden
      (fun q hq=>by obtain ⟨h1,h2,h3,h4,h5⟩:=hJ q hq;exact ⟨h1,h2,h3,h4⟩)
      (fun q hq=>(hJ q hq).2.2.2.2) hsize hbuf hphys hscale hn hL hT hK0 hK hlog
      hwidth' hpow' hM hN0 hR hN hN2 hN3
  obtain ⟨hs0,hsU,hsV,hspar,hsc,hsm⟩:=hE s hsE
  refine ⟨s,G,hG,f,hs0,hspar,hNG,?_,hdis,hdiv,hfull⟩
  intro q hq
  have hqW:W≤q:=(hJ q (hG hq)).2.1.le
  have hlow:p^j*W*U≤p^j*(s*q):=by
    have hh:=Nat.mul_le_mul_left (p^j) (Nat.mul_le_mul hsU hqW)
    nlinarith only [hh]
  exact ⟨haU.trans_le hlow,hgood q hq⟩
#print axioms eventual_rough_physical_menu
end Erdos287

namespace Erdos287
/-- Use a square logarithmic scale n=m^2, so the integer target
m^9 lies strictly between the cubic threshold and the prime-column supply. -/
theorem eventual_rough_fourier_columns:
    ∀ᶠ m:ℕ in atTop,∀ p:ℕ,p.Prime→2*m^10≤p→Real.log (2*(p:ℝ))≤(m:ℝ)^2→
      let J:=protectedHalfColumns p (m^10)
      (∀ q∈J,q.Prime∧m^10<q∧q≤2*m^10∧q.Coprime p∧q≠p)∧
      2*m^9≤J.card∧
      Real.log ((2*m^10+2)*p:ℕ)<(((2*m^2:ℕ):ℝ)+1)*Real.log (m^10:ℕ)∧
      2*Real.log (2*(p:ℝ))≤((m^9:ℕ):ℝ)∧
      28*((2*m^2:ℕ):ℝ)<((m^9:ℕ):ℝ)∧
      128*((2*m^2:ℕ):ℝ)^2*(2*((m^10:ℕ):ℝ))^2*Real.log (2*(p:ℝ))<(((m^9:ℕ):ℝ))^3 := by
  have htop2:Tendsto (fun m:ℕ=>m^2) atTop atTop:=tendsto_pow_atTop (by decide)
  have htop10:Tendsto (fun m:ℕ=>m^10) atTop atTop:=tendsto_pow_atTop (by decide)
  filter_upwards [htop2.eventually eventual_protected_fourier_slack,
    htop2.eventually eventual_log_column_scale,htop10.eventually eventual_protected_half_columns_count,
    eventually_ge_atTop (10000000:ℕ)] with m hslack hlogscale hcard hm
  intro p hp hwp hlogp
  let J:=protectedHalfColumns p (m^10)
  have hmR:(10000000:ℝ)≤m:=by exact_mod_cast hm
  have hm1:1≤(m:ℝ):=by linarith
  have hW:2≤m^10:=by
    exact (show 2≤m by omega).trans (by simpa using Nat.pow_le_pow_right (by omega:0<m) (show 1≤10 by decide))
  have hgeom:∀ q∈J,q.Prime∧m^10<q∧q≤2*m^10∧q.Coprime p∧q≠p:=by
    intro q hq
    obtain ⟨h1,h2,h3,h4,h5⟩:=protected_half_columns_geometry p (m^10) hW q hq
    exact ⟨h1,h4,h5,(Nat.coprime_primes h1 hp).mpr h3,h3⟩
  have hWpositive:0<Real.log (2*(m:ℝ)^10):=Real.log_pos (by
    have h:=one_le_pow₀ (n:=10) hm1
    linarith)
  have heq:(m^2:ℕ)^5=m^10:=by rw [←pow_mul]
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
  have hslack':Real.log ((2*m^10+2)*p:ℕ)<(((2*m^2:ℕ):ℝ)+1)*Real.log (m^10:ℕ):=by
    have hh:=hslack p (by rwa [heq]) (by push_cast;exact hlogp)
    simpa only [heq] using hh.1
  have hpow:(m:ℝ)^2≤(m:ℝ)^9:=pow_le_pow_right₀ hm1 (by decide)
  have hpow2:(m:ℝ)^2*56<(m:ℝ)^9:=by
    have h1:56<(m:ℝ)^7:=by
      have h2:(m:ℝ)≤(m:ℝ)^7:=by simpa using pow_le_pow_right₀ hm1 (show 1≤7 by decide)
      linarith
    nlinarith only [mul_lt_mul_of_pos_left h1 (show (0:ℝ)<(m:ℝ)^2 by positivity)]
  have hcubic:128*((2*m^2:ℕ):ℝ)^2*(2*((m^10:ℕ):ℝ))^2*Real.log (2*(p:ℝ))<(((m^9:ℕ):ℝ))^3:=by
    push_cast
    have h1:=mul_le_mul_of_nonneg_left hlogp (show (0:ℝ)≤128*(2*(m:ℝ)^2)^2*(2*(m:ℝ)^10)^2 by positivity)
    have h2:2048*(m:ℝ)^26<(m:ℝ)^27:=by
      have h:=mul_lt_mul_of_pos_right (show (2048:ℝ)<m by linarith) (show (0:ℝ)<(m:ℝ)^26 by positivity)
      nlinarith only [h]
    nlinarith only [h1,h2]
  exact ⟨hgeom,by exact_mod_cast hN,hslack',by push_cast;nlinarith only [hlogp,hpow2],
    by push_cast;nlinarith only [hpow2],hcubic⟩
#print axioms eventual_rough_fourier_columns
end Erdos287

namespace Erdos287
/-- Actual prime columns and smooth multipliers are supplied at
once. Only the ambient quantitative layer/width hypotheses remain. -/
theorem eventual_rough_actual_menu (d L c:ℕ) (hd:2≤d):
    ∃ D B0:ℕ,0<D∧∀ᶠ m:ℕ in atTop,
    ∀ M p j a K n:ℕ,
    p.Prime→p≠2→0<j→j≤Nat.log p M→2*m^10≤p→Real.log (2*(p:ℝ))≤(m:ℝ)^2→
    5*a≤2*M→max 1000 (40*(B0+1))≤M/(p^j*m^10)→
    100000*(m^10+1)≤(Nat.sqrt (p^j*m^10)).sqrt→
    (5*m^10)^d*(2^(d*(4*d*d))* (M/(p^j*m^10))) < (Nat.sqrt (p^j*m^10))^d→
    2≤n→L≤n→5*Nat.sqrt (p^j*m^10)≤2^n→0<K→K≤L*n^c→Nat.log 2 M≤n→
    40*n^(c+2+8*(648*D*(c+3)+44))≤M/(p^j*m^10)→
    40*((256*320*D^2*L^2+16*D*L+16*80*D*L)*n^(2*c+4)+16*D*L*n^(c+3))≤M/(p^j*m^10)→
    16*80*D*L*n^(c+3)≤M.sqrt→
    ∃ s:ℕ,∃ G⊆protectedHalfColumns p (m^10),∃ f:ℕ→ℕ,
      0<s∧s%2=0∧m^9≤G.card∧
      (∀ q∈G,a<p^j*(s*q)∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  obtain ⟨D,B0,hD,hmenu⟩:=eventual_rough_physical_menu d L c hd
  refine ⟨D,B0,hD,?_⟩
  filter_upwards [eventual_rough_fourier_columns,eventually_ge_atTop (2:ℕ)] with m hm hm2
  intro M p j a K n hp hp2 hj hjlog hwp hlogp ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM
  obtain ⟨hJ,hN0,hR,hN,hN2,hN3⟩:=hm p hp hwp hlogp
  have hW:16≤m^10:=(show 16≤2^10 by decide).trans (Nat.pow_le_pow_left hm2 _)
  exact hmenu M p j (m^10) a (m^9) (2*m^2) K n (protectedHalfColumns p (m^10))
    hp hp2 hj hjlog hW hwp hJ ha hB hsize hbuffer hn hL hT hK0 hK hlog hwidth hpow hM
    hN0 hR hN hN2 hN3
#print axioms eventual_rough_actual_menu
end Erdos287
