import EventualMarkerRecursion
open Filter Asymptotics
open scoped BigOperators Topology
namespace Erdos287

theorem eventually_marker_count_upper :
    ∃ N:ℕ,∀ n≥N,∀ Y:ℕ, (markerPrimes n Y).card≤(2:ℝ)*(n:ℝ)/Real.log n := by
  have hpos:∀ᶠ x:ℝ in atTop,(x/Real.log x)≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have hlim:Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)/(x/Real.log x)) atTop (𝓝 1):=
    (isEquivalent_iff_tendsto_one hpos).mp Nat.isEquivalent_primeCounting
  have hh:=tendsto_natCast_atTop_atTop.eventually
    (hlim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)))
  have h:∀ᶠ n:ℕ in atTop, (Nat.primeCounting n:ℝ)/(n/Real.log n)<2 ∧ 2≤n:=by
    filter_upwards [hh,eventually_ge_atTop (2:ℕ)] with n h1 h2
    simpa using And.intro h1 h2
  rw [eventually_atTop] at h
  obtain ⟨N,hN⟩:=h
  refine ⟨N,?_⟩
  intro n hn Y
  obtain ⟨hπ,hn2⟩:=hN n hn
  have hx:(1:ℝ)<n:=by exact_mod_cast (show 1<n by omega)
  have hdiv:0<(n:ℝ)/Real.log n:=div_pos (by linarith) (Real.log_pos hx)
  have hupper: (Nat.primeCounting n:ℝ)<2*(n/Real.log n):=(div_lt_iff₀ hdiv).mp hπ
  have hc:(markerPrimes n Y).card≤Nat.primeCounting n:=by
    rw [←Nat.primesLE_card_eq_primeCounting];exact Finset.card_filter_le _ _
  rw [mul_div_assoc]
  exact (by exact_mod_cast hc : ((markerPrimes n Y).card:ℝ)≤Nat.primeCounting n).trans hupper.le

theorem eventually_fixed_marker_child_count (J:ℕ) (hJ:0<J) :
    ∃ B:ℕ,∀ n≥B,
      (1/(2*(J:ℝ)*(J+1)))*(n:ℝ)/Real.log n≤
      (((markerPrimes n (markerCutoff n)).filter (fun p=>n/p=J)).card:ℝ) := by
  obtain ⟨B,hB⟩:=eventually_fixed_child_count J hJ
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he:∀ᶠ n:ℕ in atTop,4*((J:ℝ)+1)≤Real.log n ∧ B≤n ∧ 2≤n:=by
    filter_upwards [hlog.eventually_ge_atTop (4*((J:ℝ)+1)),eventually_ge_atTop B,eventually_ge_atTop (2:ℕ)] with n h1 h2 h3
    exact ⟨h1,h2,h3⟩
  rw [eventually_atTop] at he
  obtain ⟨N,hN⟩:=he
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hlog,hBn,hn2⟩:=hN n hn
  obtain ⟨P,hP,hPP⟩:=hB n hBn
  have hln:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hsub:P⊆(markerPrimes n (markerCutoff n)).filter (fun p=>n/p=J):=by
    intro p hp
    obtain ⟨hpr,he⟩:=hPP p hp
    have hpn:p≤n:=by
      have h1:0<n/p:=by rw [he]; exact hJ
      by_contra! h
      rw [Nat.div_eq_of_lt h] at h1
      omega
    have hhi:n<p*(J+1):=by
      have hh: n/p<J+1:=by omega
      simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hpr.pos).mp hh
    have hhiR:(n:ℝ)<(p:ℝ)*((J:ℝ)+1):=by exact_mod_cast hhi
    have hpR:(0:ℝ)<p:=by exact_mod_cast hpr.pos
    have hmark:4*(n:ℝ)<(p:ℝ)*Real.log n:=by
      nlinarith [mul_le_mul_of_nonneg_left hlog hpR.le]
    have hy:4*(n:ℝ)/Real.log n<(p:ℝ):=(div_lt_iff₀ hln).2 hmark
    have hf:(markerCutoff n:ℝ)≤4*(n:ℝ)/Real.log n:=Nat.floor_le (by positivity)
    have hpY:markerCutoff n<p:=by exact_mod_cast hf.trans_lt hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,hpr⟩,hpY⟩,he⟩
  have hc:(P.card:ℝ)≤((markerPrimes n (markerCutoff n)).filter (fun p=>n/p=J)).card:=by
    exact_mod_cast Finset.card_le_card hsub
  exact ((div_le_iff₀ hln).2 hP).trans hc

#print axioms eventually_marker_count_upper
#print axioms eventually_fixed_marker_child_count
end Erdos287
