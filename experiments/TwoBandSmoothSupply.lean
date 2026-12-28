import PrimeBandProductMass
open Filter
open scoped BigOperators Topology
namespace Erdos287
noncomputable section
def dyadicPrimeBand (a b n:ℕ) : Finset ℕ :=
  (Finset.Icc (a*n) (b*n)).biUnion (fun j=>halfPrimePool (2^j))

theorem dyadicPrimeBand_geometry (a b n q:ℕ) (h:1≤a*n)
    (hq:q∈dyadicPrimeBand a b n) :
    q.Prime ∧ 2^(a*n-1)<q ∧ q≤2^(b*n) := by
  obtain ⟨j,hj,hqj⟩:=Finset.mem_biUnion.mp hq
  obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hj
  have hj1:1≤j:=h.trans hl
  have he:2^j/2=2^(j-1):=by
    calc
      2^j/2=2^(j-1+1)/2:=by congr 2 <;> omega
      _=2^(j-1):=by rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<2)]
  obtain ⟨hq1,hq2⟩:=Finset.mem_sdiff.mp hqj
  have hp:=Nat.mem_primesLE.mp hq1
  refine ⟨hp.2,?_,hp.1.trans (Nat.pow_le_pow_right (by decide) hu)⟩
  have hlow:2^(j-1)<q:=by
    by_contra! ht
    exact hq2 (Nat.mem_primesLE.mpr ⟨by simpa [he] using ht,hp.2⟩)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hlow

theorem dyadicPrimeBand_disjoint (a b c d n:ℕ) (ha:1≤a*n)
    (hc:1≤c*n) (hbc:b*n<c*n) :
    Disjoint (dyadicPrimeBand a b n) (dyadicPrimeBand c d n) := by
  apply Finset.disjoint_left.mpr
  intro q hq hr
  have h1: q≤2^(b*n):=(dyadicPrimeBand_geometry a b n q ha hq).2.2
  have h2:2^(c*n-1)<q:=(dyadicPrimeBand_geometry c d n q hc hr).2.1
  exact (not_lt_of_ge (h1.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h2

/-- Excluding any single prime loses at most the reciprocal
of the bottom of the band, uniformly in the excluded prime. -/
theorem dyadicPrimeBand_erase_mass (a b n p:ℕ) (ha:1≤a*n) :
    (∑ q∈dyadicPrimeBand a b n,(1:ℝ)/q) -
      1/(2:ℝ)^(a*n-1) ≤
    ∑ q∈(dyadicPrimeBand a b n).erase p,(1:ℝ)/q := by
  classical
  by_cases hp:p∈dyadicPrimeBand a b n
  · have hp' := dyadicPrimeBand_geometry a b n p ha hp
    have hle:1/(p:ℝ)≤1/(2:ℝ)^(a*n-1):=by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hp'.2.1.le
    have he:=Finset.sum_erase_add (s:=dyadicPrimeBand a b n) (f:=fun q:ℕ=>(1:ℝ)/q) hp
    linarith
  · rw [Finset.erase_eq_of_notMem hp]
    have hpos:0≤1/(2:ℝ)^(a*n-1):=by positivity
    linarith
#print axioms dyadicPrimeBand_geometry
#print axioms dyadicPrimeBand_disjoint
#print axioms dyadicPrimeBand_erase_mass
end
end Erdos287

namespace Erdos287
open Filter
noncomputable section
theorem eventual_erased_band_mass (a b:ℕ) (ha:1≤a) (hab:a<b) :
    ∀ᶠ n:ℕ in atTop, ∀ p:ℕ,
    ((b-a:ℕ):ℝ)/(10*(b:ℝ)*Real.log 2) ≤
      ∑ q∈(dyadicPrimeBand a b n).erase p,(1:ℝ)/q := by
  let c:ℝ:=((b-a:ℕ):ℝ)/(10*(b:ℝ)*Real.log 2)
  have hc:0<c:=by
    dsimp [c]
    have hl:0<Real.log 2:=Real.log_pos (by norm_num)
    have hb:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
    exact div_pos (by exact_mod_cast (show 0<b-a by omega)) (by positivity)
  have hgeo:Tendsto (fun n:ℕ=>(1:ℝ)/(2:ℝ)^n) atTop (𝓝 0):=by
    simpa [one_div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num))
  have he:=hgeo.eventually (gt_mem_nhds hc)
  have htop:Tendsto (fun n:ℕ=>n-1) atTop atTop:=tendsto_atTop_atTop.mpr (by
    intro k;exact ⟨k+1,fun n hn=>by omega⟩)
  filter_upwards [eventual_power_band_reciprocal_mass a b ha hab,htop.eventually he,eventually_ge_atTop (1:ℕ)] with n h1 h2 hn
  intro p
  have han:1≤a*n:=by nlinarith
  have hp:=dyadicPrimeBand_erase_mass a b n p han
  have hna:n≤a*n:=by nlinarith
  have hpow:(2:ℝ)^(n-1)≤(2:ℝ)^(a*n-1):=pow_le_pow_right₀ (by norm_num) (by omega)
  have hle:1/(2:ℝ)^(a*n-1)≤1/(2:ℝ)^(n-1):=one_div_le_one_div_of_le (by positivity) hpow
  have h1':2*c≤∑ q∈dyadicPrimeBand a b n,(1:ℝ)/q:=by
    convert h1 using 1
    dsimp [c];ring
    rfl
  change c≤_
  linarith
#print axioms eventual_erased_band_mass
end
end Erdos287

namespace Erdos287
noncomputable section
def twoBandFamily (n p:ℕ) : Finset (Finset ℕ) :=
  ((dyadicPrimeBand 3 4 n).erase p).image (fun q=>{q}) |>.biUnion
    (fun A=>((dyadicPrimeBand 5 6 n).erase p).image (fun q=>insert q A))

theorem twoBandFamily_mass (n p:ℕ) (hn:1≤n) :
    reciprocalProductMass (twoBandFamily n p)=
      (∑ q∈(dyadicPrimeBand 3 4 n).erase p,(1:ℝ)/q)*
      (∑ q∈(dyadicPrimeBand 5 6 n).erase p,(1:ℝ)/q) := by
  classical
  unfold twoBandFamily
  rw [reciprocalProductMass_extend]
  · unfold reciprocalProductMass
    rw [Finset.sum_image]
    · simp
    · intro a ha b hb he
      simpa using he
  · intro A hA
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hA
    have hd:=dyadicPrimeBand_disjoint 3 4 5 6 n (by omega) (by omega) (by omega)
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_singleton] at ha
    subst a
    exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hb)

theorem eventual_twoBandFamily_mass :
    ∀ᶠ n:ℕ in atTop, ∀ p:ℕ,
     (1/(40*Real.log 2))*(1/(60*Real.log 2))≤reciprocalProductMass (twoBandFamily n p) := by
  filter_upwards [eventual_erased_band_mass 3 4 (by decide) (by decide),
    eventual_erased_band_mass 5 6 (by decide) (by decide),
    eventually_ge_atTop (1:ℕ)] with n h1 h2 hn
  intro p
  rw [twoBandFamily_mass n p hn]
  have h1':1/(40*Real.log 2)≤∑ q∈(dyadicPrimeBand 3 4 n).erase p,(1:ℝ)/q:=by
    have hh:=h1 p
    convert hh using 1 <;> norm_num [Nat.cast_ofNat] <;> ring
  have h2':1/(60*Real.log 2)≤∑ q∈(dyadicPrimeBand 5 6 n).erase p,(1:ℝ)/q:=by
    have hh:=h2 p
    convert hh using 1 <;> norm_num [Nat.cast_ofNat] <;> ring
  have hl:0<Real.log 2:=Real.log_pos (by norm_num)
  exact mul_le_mul h1' h2' (by positivity) (le_trans (by positivity) h1')

#print axioms twoBandFamily_mass
#print axioms eventual_twoBandFamily_mass
end
end Erdos287

namespace Erdos287
theorem twoBandFamily_geometry (n p:ℕ) (hn:2≤n) (A:Finset ℕ) (hA:A∈twoBandFamily n p) :
    (∀ q∈A,q.Prime∧2^(2*n)≤q∧q≤2^(6*n)∧q≠p∧q≠2) ∧
    2^(6*n)≤∏ q∈A,q ∧ (∏ q∈A,q)≤2^(10*n) := by
  classical
  obtain ⟨B,hB,hAB⟩:=Finset.mem_biUnion.mp hA
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hAB
  have hqg:=dyadicPrimeBand_geometry 3 4 n q (by omega) (Finset.mem_of_mem_erase hq)
  have hrg:=dyadicPrimeBand_geometry 5 6 n r (by omega) (Finset.mem_of_mem_erase hr)
  have hqr:q<r:=lt_of_le_of_lt (hqg.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega))) hrg.2.1
  have H : ∀ z:ℕ,2^(2*n)≤z→z≠2:=by
    intro z hz
    have hpow:4≤2^(2*n):=by
      exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤2*n)
    omega
  have hqL:2^(2*n)≤q:=(Nat.pow_le_pow_right (by decide) (by omega : 2*n≤3*n-1)).trans hqg.2.1.le
  have hrL:2^(2*n)≤r:=(Nat.pow_le_pow_right (by decide) (by omega : 2*n≤5*n-1)).trans hrg.2.1.le
  constructor
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hrg.1,hrL,hrg.2.2,Finset.ne_of_mem_erase hr,H _ hrL⟩
    · exact ⟨hqg.1,hqL,hqg.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega)),Finset.ne_of_mem_erase hq,H _ hqL⟩
  · rw [Finset.prod_insert (by simpa using hqr.ne.symm),Finset.prod_singleton]
    constructor
    · have hl:2^(5*n-1)*2^(3*n-1)≤r*q:=Nat.mul_le_mul hrg.2.1.le hqg.2.1.le
      rw [←pow_add] at hl
      exact (Nat.pow_le_pow_right (by decide) (by omega : 6*n≤5*n-1+(3*n-1))).trans hl
    · have hu:=Nat.mul_le_mul hrg.2.2 hqg.2.2
      rw [←pow_add] at hu
      simpa [show 6*n+4*n=10*n by omega] using hu

#print axioms twoBandFamily_geometry
end Erdos287

namespace Erdos287
/-- A uniform positive density of ordinarily smooth, parity-matched,
p-free multipliers in every sufficiently wide interval at dyadic
scale. All product geometry and prime supply are unconditional. -/
theorem eventual_twoBand_smooth_supply :
    ∀ᶠ n:ℕ in atTop,∀ U V ε p:ℕ,
      0<U→U≤V→V≤2^(12*n)→8*2^(10*n)≤V-U→
      p.Prime→p≠2→ε<2→
      (((V-U:ℕ):ℝ)/8)*((1/(40*Real.log 2))*(1/(60*Real.log 2)))≤
      (2:ℝ)^6*((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ) := by
  filter_upwards [eventual_twoBandFamily_mass,eventually_ge_atTop (2:ℕ)] with n hm hn
  intro U V ε p hU hUV hV hW hp hp2 hε
  have hL:2≤2^(2*n):=by
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤2*n)
  have hK:V<(2^(2*n))^(6+1):=by
    rw [←pow_mul]
    exact hV.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  let P:=twoBandFamily n p
  have H:=parity_smooth_supply_from_mass U V (2^(6*n)) (2^(2*n)) 6 ε p hU hUV hL hK hp hp2 hε P
    (fun A hA=>(twoBandFamily_geometry n p hn A hA).1) ?_ ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (hm p) (by positivity)).trans H
  · intro A hA
    exact lt_of_lt_of_le (by positivity : 0<2^(6*n)) (twoBandFamily_geometry n p hn A hA).2.1
  · intro A hA
    have hgeo:2^(6*n)≤∏ q∈A,q:=(twoBandFamily_geometry n p hn A hA).2.1
    have hpos:0<∏ q∈A,q:=lt_of_lt_of_le (by positivity) hgeo
    apply (Nat.div_le_iff_le_mul_add_pred hpos).2
    have hmul:2^(12*n)≤(2^(6*n):ℕ)*(∏ q∈A,q):=by
      rw [show 12*n=6*n+6*n by omega,pow_add]
      exact Nat.mul_le_mul_left _ hgeo
    have hh:V≤(∏ q∈A,q)*(2^(6*n):ℕ):=hV.trans (by simpa only [mul_comm (2^(6*n):ℕ) (∏ q∈A,q)] using hmul)
    omega
  · intro A hA
    exact (Nat.mul_le_mul_left 8 (twoBandFamily_geometry n p hn A hA).2.2).trans hW

#print axioms eventual_twoBand_smooth_supply
end Erdos287
