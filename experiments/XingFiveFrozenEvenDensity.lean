import XingFiveFrozenGapCube
import AnchorQuantitativePrimeBand
open scoped BigOperators Topology
open Filter
namespace Erdos287
open Classical
noncomputable section
/-- For upper-half intervals the band M/6 < p < M/4 offers even
cofactor four. Together with cofactor two for M/3 < p < M/2,
the gap-safe cube can be much larger than the old top-third cube. -/
theorem xing_five_even_density :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,
      0<a→2*a≤M→6*Y≤M→(∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      ∃ F:Finset ℕ,
        (∀ n∈F,a<n∧n<M∧n%2=0)∧
        (∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M<6*p^e∧35<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)∧
        (M:ℝ)/9≤(F.card:ℝ)*Real.log M := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/6) (1/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩:=eventually_prime_count_band (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hlogev:∀ᶠ M:ℕ in atTop,(35:ℝ)<Real.log ((1/6:ℝ)*M):=by
    have ht:Tendsto (fun M:ℕ=>(1/6:ℝ)*M) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    exact (Real.tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop _)
  obtain ⟨L,hL⟩:=eventually_atTop.mp hlogev
  have hlogev':∀ᶠ M:ℕ in atTop,(2:ℝ)*Real.log (M:ℝ)<M/60:=by
    have h:Filter.Tendsto (fun x:ℝ=> Real.log x / x) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2:=tendsto_natCast_atTop_atTop.eventually (h.eventually_lt_const (by norm_num : (0:ℝ)<1/120))
    filter_upwards [h2,eventually_gt_atTop (0:ℕ)] with M hm hm0
    have h':= (div_lt_iff₀ (show (0:ℝ)<M by exact_mod_cast hm0)).mp hm
    linarith
  obtain ⟨Z,hZ⟩:=eventually_atTop.mp hlogev'
  refine ⟨max (max (max B C) (max L Z)) 30,?_⟩
  intro M hM K Y a ha haM hy hK
  have h30:30≤M:=(le_max_right _ _).trans hM
  have hBC:max B C≤M:=(le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hLZ:max L Z≤M:=(le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨P,hp,hP⟩:=hB M ((le_max_left _ _).trans hBC)
  obtain ⟨Q,hq,hQ⟩:=hC M ((le_max_right _ _).trans hBC)
  let X:=P.image (fun p=>4*p)
  let W:=Q.image (fun p=>2*p)
  let G:=X∪W
  let F:=G.erase M
  have hdis:Disjoint X W:=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hm
    have he':q=2*p:=by omega
    have hpr:=(hQ q hq).1
    have hp':1<p:=(hP p hp).1.one_lt
    rw [he'] at hpr
    have hh:2∣2*p:=dvd_mul_right _ _
    have hq' := hpr.eq_one_or_self_of_dvd _ hh
    omega
  have hGc:G.card=P.card+Q.card:=by
    dsimp [G];rw [Finset.card_union_of_disjoint hdis]
    congr 1
    · exact Finset.card_image_of_injective P (fun i j h=>by change 4*i=4*j at h;omega)
    · exact Finset.card_image_of_injective Q (fun i j h=>by change 2*i=2*j at h;omega)
  have hG:∀ n∈G,∃ p:ℕ,p.Prime∧Y<p∧M<6*p∧35<Real.log (p:ℝ)∧p∣n∧a<n∧n≤M∧n%2=0:=by
    intro n hn
    have common (p:ℕ) (hp:p.Prime) (hl:(1/6:ℝ)*M<p):
        Y<p∧M<6*p∧35<Real.log (p:ℝ):=by
      have h':M<6*p:=by exact_mod_cast (show (M:ℝ)<6*(p:ℝ) by linarith)
      have hlogp:35<Real.log (p:ℝ):=(hL M ((le_max_left _ _).trans hLZ)).trans (Real.log_lt_log (by positivity) hl)
      exact ⟨by omega,by omega,hlogp⟩
    rcases Finset.mem_union.mp hn with hn|hn
    · obtain ⟨p,hh,rfl⟩:=Finset.mem_image.mp hn
      obtain ⟨hpr,hl,hu⟩:=hP p hh
      obtain ⟨hy',hM',hlog'⟩:=common p hpr hl
      have h1:M<6*p:=by exact_mod_cast (show (M:ℝ)<6*(p:ℝ) by linarith)
      have h2:4*p≤M:=by exact_mod_cast (show 4*(p:ℝ)≤M by linarith)
      exact ⟨p,hpr,hy',hM',hlog',dvd_mul_left _ _,by omega,h2,by omega⟩
    · obtain ⟨p,hh,rfl⟩:=Finset.mem_image.mp hn
      obtain ⟨hpr,hl,hu⟩:=hQ p hh
      have hpos:(0:ℝ)<M:=by positivity
      have hlo:(1/6:ℝ)*M<p:=by linarith
      obtain ⟨hy',hM',hlog'⟩:=common p hpr hlo
      have h1:M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
      have h2:2*p≤M:=by exact_mod_cast (show 2*(p:ℝ)≤M by linarith)
      exact ⟨p,hpr,hy',hM',hlog',dvd_mul_left _ _,by omega,h2,by omega⟩
  refine ⟨F,?_,?_,?_⟩
  · intro n hn
    obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hn
    obtain ⟨p,_,_,_,_,_,ha',hM',hev⟩:=hG n hm
    exact ⟨ha',lt_of_le_of_ne hM' hne,hev⟩
  · intro n hn
    obtain ⟨p,hpr,hy',hM',hlog',hdiv,_,_,_⟩:=hG n (Finset.mem_of_mem_erase hn)
    exact ⟨p,1,hpr,by decide,by simpa using hM',hlog',by simpa using hK p hpr hy',by simpa using hdiv⟩
  · have hcard:G.card≤F.card+1:=by
      by_cases hm:M∈G
      · have hh:=Finset.card_erase_add_one hm
        exact hh.symm.le
      · dsimp [F];rw [Finset.erase_eq_of_notMem hm];omega
    have hc:((G.card:ℕ):ℝ)≤(F.card:ℝ)+1:=by exact_mod_cast hcard
    have hlog:0≤Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
    have hh:=mul_le_mul_of_nonneg_right hc hlog
    rw [hGc,Nat.cast_add] at hh
    norm_num at hp hq
    have hz:=hZ M ((le_max_right _ _).trans hLZ)
    nlinarith
#print axioms xing_five_even_density
end
end Erdos287
