import TwoBandSmoothSupply
open Filter
open scoped Topology BigOperators
namespace Erdos287
noncomputable section
def bandPair (a b c d n p:ℕ) : Finset (Finset ℕ) :=
  ((dyadicPrimeBand a b n).erase p).image (fun q=>{q}) |>.biUnion
    (fun A=>((dyadicPrimeBand c d n).erase p).image (fun q=>insert q A))

theorem bandPair_mass (a b c d n p:ℕ) (ha:1≤a*n) (hc:1≤c*n) (hbc:b*n<c*n) :
    reciprocalProductMass (bandPair a b c d n p)=
      (∑ q∈(dyadicPrimeBand a b n).erase p,(1:ℝ)/q)*
      (∑ q∈(dyadicPrimeBand c d n).erase p,(1:ℝ)/q) := by
  classical
  unfold bandPair
  rw [reciprocalProductMass_extend]
  · unfold reciprocalProductMass
    rw [Finset.sum_image]
    · simp
    · intro a ha b hb he
      simpa using he
  · intro A hA
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hA
    have hd:=dyadicPrimeBand_disjoint a b c d n ha hc hbc
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_singleton] at hx
    subst x
    exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hy)

def threeBandFamily (n p:ℕ) : Finset (Finset ℕ) :=
  (bandPair 5 6 7 8 n p).biUnion
    (fun A=>((dyadicPrimeBand 9 10 n).erase p).image (fun q=>insert q A))

theorem threeBandFamily_mass (n p:ℕ) (hn:1≤n) :
    reciprocalProductMass (threeBandFamily n p)=
      (∑ q∈(dyadicPrimeBand 5 6 n).erase p,(1:ℝ)/q)*
      (∑ q∈(dyadicPrimeBand 7 8 n).erase p,(1:ℝ)/q)*
      (∑ q∈(dyadicPrimeBand 9 10 n).erase p,(1:ℝ)/q) := by
  classical
  unfold threeBandFamily
  rw [reciprocalProductMass_extend,bandPair_mass _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  intro A hA
  obtain ⟨B,hB,hAB⟩:=Finset.mem_biUnion.mp hA
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hAB
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact Finset.disjoint_left.mp
      (dyadicPrimeBand_disjoint 7 8 9 10 n (by omega) (by omega) (by omega))
      (Finset.mem_of_mem_erase hr) (Finset.mem_of_mem_erase hy)
  · exact Finset.disjoint_left.mp
      (dyadicPrimeBand_disjoint 5 6 9 10 n (by omega) (by omega) (by omega))
      (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hy)

theorem eventual_threeBandFamily_mass :
    ∀ᶠ n:ℕ in atTop, ∀ p:ℕ,
     (1/(60*Real.log 2))*(1/(80*Real.log 2))*(1/(100*Real.log 2))≤
        reciprocalProductMass (threeBandFamily n p) := by
  filter_upwards [eventual_erased_band_mass 5 6 (by decide) (by decide),
    eventual_erased_band_mass 7 8 (by decide) (by decide),
    eventual_erased_band_mass 9 10 (by decide) (by decide),
    eventually_ge_atTop (1:ℕ)] with n h1 h2 h3 hn
  intro p
  rw [threeBandFamily_mass n p hn]
  have h1':1/(60*Real.log 2)≤∑ q∈(dyadicPrimeBand 5 6 n).erase p,(1:ℝ)/q:=by
    have hh:=h1 p
    convert hh using 1 <;> norm_num [Nat.cast_ofNat]
  have h2':1/(80*Real.log 2)≤∑ q∈(dyadicPrimeBand 7 8 n).erase p,(1:ℝ)/q:=by
    have hh:=h2 p
    convert hh using 1 <;> norm_num [Nat.cast_ofNat]
  have h3':1/(100*Real.log 2)≤∑ q∈(dyadicPrimeBand 9 10 n).erase p,(1:ℝ)/q:=by
    have hh:=h3 p
    convert hh using 1 <;> norm_num [Nat.cast_ofNat]
  have hl:0<Real.log 2:=Real.log_pos (by norm_num)
  have h12:=mul_le_mul h1' h2' (by positivity) (le_trans (by positivity) h1')
  exact mul_le_mul h12 h3' (by positivity) (h12.trans' (by positivity))
#print axioms bandPair_mass
#print axioms threeBandFamily_mass
#print axioms eventual_threeBandFamily_mass
end
end Erdos287

namespace Erdos287
theorem threeBandFamily_geometry (n p:ℕ) (hn:3≤n) (A:Finset ℕ) (hA:A∈threeBandFamily n p) :
    (∀ q∈A,q.Prime∧2^(4*n)≤q∧q≤2^(10*n)∧q≠p∧q≠2) ∧
    2^(20*n)≤∏ q∈A,q ∧ (∏ q∈A,q)≤2^(24*n) := by
  classical
  obtain ⟨B,hB,hAB⟩:=Finset.mem_biUnion.mp hA
  obtain ⟨C,hC,hBC⟩:=Finset.mem_biUnion.mp hB
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hC
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hBC
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hAB
  have hqg:=dyadicPrimeBand_geometry 5 6 n q (by omega) (Finset.mem_of_mem_erase hq)
  have hrg:=dyadicPrimeBand_geometry 7 8 n r (by omega) (Finset.mem_of_mem_erase hr)
  have htg:=dyadicPrimeBand_geometry 9 10 n t (by omega) (Finset.mem_of_mem_erase ht)
  have hqr:q<r:=lt_of_le_of_lt (hqg.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega))) hrg.2.1
  have hrt:r<t:=lt_of_le_of_lt (hrg.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega))) htg.2.1
  have hqt:q<t:=hqr.trans hrt
  have H : ∀ z:ℕ,2^(4*n)≤z→z≠2:=by
    intro z hz
    have hpow:4≤2^(4*n):=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤4*n)
    omega
  have hqL:2^(4*n)≤q:=(Nat.pow_le_pow_right (by decide) (by omega : 4*n≤5*n-1)).trans hqg.2.1.le
  have hrL:2^(4*n)≤r:=(Nat.pow_le_pow_right (by decide) (by omega : 4*n≤7*n-1)).trans hrg.2.1.le
  have htL:2^(4*n)≤t:=(Nat.pow_le_pow_right (by decide) (by omega : 4*n≤9*n-1)).trans htg.2.1.le
  constructor
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨htg.1,htL,htg.2.2,Finset.ne_of_mem_erase ht,H _ htL⟩
    · exact ⟨hrg.1,hrL,hrg.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega)),Finset.ne_of_mem_erase hr,H _ hrL⟩
    · exact ⟨hqg.1,hqL,hqg.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega)),Finset.ne_of_mem_erase hq,H _ hqL⟩
  · rw [Finset.prod_insert (by simp [hrt.ne.symm,hqt.ne.symm]),Finset.prod_insert (by simpa using hqr.ne.symm),Finset.prod_singleton]
    constructor
    · have hl:2^(9*n-1)*(2^(7*n-1)*2^(5*n-1))≤t*(r*q):=Nat.mul_le_mul htg.2.1.le (Nat.mul_le_mul hrg.2.1.le hqg.2.1.le)
      rw [←pow_add,←pow_add] at hl
      exact (Nat.pow_le_pow_right (by decide) (by omega : 20*n≤9*n-1+(7*n-1+(5*n-1)))).trans hl
    · have hu:=Nat.mul_le_mul htg.2.2 (Nat.mul_le_mul hrg.2.2 hqg.2.2)
      rw [←pow_add,←pow_add] at hu
      simpa [show 10*n+(8*n+6*n)=24*n by omega] using hu

#print axioms threeBandFamily_geometry
end Erdos287

namespace Erdos287
theorem eventual_threeBand_smooth_supply :
    ∀ᶠ n:ℕ in atTop,∀ U V ε p:ℕ,
      0<U→U≤V→V≤2^(30*n)→8*2^(24*n)≤V-U→
      p.Prime→p≠2→ε<2→
      (((V-U:ℕ):ℝ)/8)*((1/(60*Real.log 2))*(1/(80*Real.log 2))*(1/(100*Real.log 2)))≤
      (2:ℝ)^7*((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(10*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ) := by
  filter_upwards [eventual_threeBandFamily_mass,eventually_ge_atTop (3:ℕ)] with n hm hn
  intro U V ε p hU hUV hV hW hp hp2 hε
  have hL:2≤2^(4*n):=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤4*n)
  have hK:V<(2^(4*n))^(7+1):=by
    rw [←pow_mul]
    exact hV.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  let P:=threeBandFamily n p
  have H:=parity_smooth_supply_from_mass U V (2^(10*n)) (2^(4*n)) 7 ε p hU hUV hL hK hp hp2 hε P
    (fun A hA=>(threeBandFamily_geometry n p hn A hA).1) ?_ ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (hm p) (by positivity)).trans H
  · intro A hA
    exact lt_of_lt_of_le (by positivity : 0<2^(20*n)) (threeBandFamily_geometry n p hn A hA).2.1
  · intro A hA
    have hgeo:2^(20*n)≤∏ q∈A,q:=(threeBandFamily_geometry n p hn A hA).2.1
    have hpos:0<∏ q∈A,q:=lt_of_lt_of_le (by positivity) hgeo
    apply (Nat.div_le_iff_le_mul_add_pred hpos).2
    have hmul:2^(30*n)≤(2^(10*n):ℕ)*(∏ q∈A,q):=by
      rw [show 30*n=10*n+20*n by omega,pow_add]
      exact Nat.mul_le_mul_left _ hgeo
    have hh:V≤(∏ q∈A,q)*(2^(10*n):ℕ):=hV.trans (by simpa only [mul_comm (2^(10*n):ℕ) (∏ q∈A,q)] using hmul)
    omega
  · intro A hA
    exact (Nat.mul_le_mul_left 8 (threeBandFamily_geometry n p hn A hA).2.2).trans hW

#print axioms eventual_threeBand_smooth_supply
end Erdos287
