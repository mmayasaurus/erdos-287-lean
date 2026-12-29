import CompactOrdinalPrimeReserve
import AnchorQuantitativePrimeBand
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open scoped BigOperators Topology
open Filter Asymptotics
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem reserve_interval_from_pnt (L:ℕ) : ∃ B:ℕ,∀ p≥B,
    (p:ℝ)/10 ≤ ((reserveMenu (ordinalPrimeReserve L) p).card+2:ℝ) *
      (p:ℝ)^(1/4:ℝ)*Real.log p := by
  obtain ⟨B,hB⟩:=Erdos287.eventually_prime_count_band (1/5) (2/5) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B+5*L+10,?_⟩
  intro p hp
  obtain ⟨O,hO,hpr⟩:=hB p (by omega)
  let a:=Nat.primeCounting (p/5)
  let b:=Nat.primeCounting (2*p/5)-1
  have hpos:(0:ℝ)<p:=by exact_mod_cast (show 0<p by omega)
  have hpR:(1:ℝ)<p:=by exact_mod_cast (show 1<p by omega)
  have hlog:=Real.log_pos hpR
  have hO':(p:ℝ)/10≤(O.card:ℝ)*Real.log p:=by norm_num at hO;linarith
  have hnon:0<O.card:=by
    by_contra! h
    have h0:O.card=0:=by omega
    rw [h0,Nat.cast_zero,zero_mul] at hO'
    linarith
  have hidx:∀ q∈O,a≤Nat.primeCounting' q ∧ Nat.primeCounting' q≤b:=by
    intro q hq
    obtain ⟨hqpr,hlo,hhi⟩:=hpr q hq
    have hlow:p<5*q:=by
      have hh:(p:ℝ)<5*(q:ℝ):=by linarith
      exact_mod_cast hh
    have hhigh:5*q≤2*p:=by
      have hh:5*(q:ℝ)≤2*(p:ℝ):=by linarith
      exact_mod_cast hh
    have hqa:p/5+1≤q:=by omega
    have hqb:q≤2*p/5:=by omega
    have hl:=Nat.monotone_primeCounting' hqa
    have hr:=Nat.monotone_primeCounting' (show q+1≤2*p/5+1 by omega)
    have he:Nat.primeCounting' (q+1)=Nat.primeCounting' q+1:=by
      change Nat.count Nat.Prime (q+1)=Nat.count Nat.Prime q+1
      rw [Nat.count_succ];simp [hqpr]
    rw [he,←Nat.primeCounting_eq_primeCounting'_succ _] at hr
    exact ⟨hl,by dsimp [b];omega⟩
  have hinj:Set.InjOn Nat.primeCounting' (↑O:Set ℕ):=by
    intro q hq r hr h
    have hqpr: q.Prime:=(hpr q hq).1
    have hrpr: r.Prime:=(hpr r hr).1
    change Nat.count Nat.Prime q=Nat.count Nat.Prime r at h
    rw [←Nat.nth_count hqpr,←Nat.nth_count hrpr,h]
  have hsub:O.image Nat.primeCounting'⊆Finset.Icc a b:=by
    intro j hj
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr (hidx q hq)
  have hcard:O.card≤b+1-a:=by
    calc
      _=(O.image Nat.primeCounting').card:=(Finset.card_image_of_injOn hinj).symm
      _≤(Finset.Icc a b).card:=Finset.card_le_card hsub
      _=b+1-a:=Nat.card_Icc _ _
  have hab:a≤b:=by omega
  have hb: b≤p:=by
    have h:=Finset.card_le_card (show Nat.primesLE (2*p/5)⊆Finset.range (2*p/5+1) by
      intro q hq;exact Finset.mem_range.mpr (by have :=(Nat.mem_primesLE.mp hq).1;omega))
    rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at h
    omega
  have hmenu:=ordinal_prime_count_lower L p a b (by
    intro j hj
    have hja: a<j:=(Finset.mem_Ioc.mp hj).1
    have hjb:j≤b:=(Finset.mem_Ioc.mp hj).2
    have hlo:p/5+1≤Nat.nth Nat.Prime j:=
      (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (show Nat.primeCounting' (p/5+1)≤j by rw [←Nat.primeCounting_eq_primeCounting'_succ];omega)
    have hhi:Nat.nth Nat.Prime j<2*p/5+1:=
      Nat.nth_lt_of_lt_count (show j<Nat.primeCounting' (2*p/5+1) by rw [←Nat.primeCounting_eq_primeCounting'_succ];dsimp [b] at hjb;omega)
    exact ⟨by omega,by omega,by omega⟩) hab
  let q:=ordinalStep b
  let m:=(reserveMenu (ordinalPrimeReserve L) p).card
  have hq:0<q:=by dsimp [q,ordinalStep];positivity
  have hineq: b+1-a≤q*(m+2):=by
    have h1:=Nat.div_mul_le_self a q
    have h2: b<(b/q+1)*q:=(Nat.div_lt_iff_lt_mul hq).mp (by omega)
    have h3:a/q≤b/q:=Nat.div_le_div_right hab
    have hm:b/q-a/q≤m:=hmenu
    have h4:b/q≤a/q+m:=by omega
    have h5:=Nat.mul_le_mul_right q h4
    have h6: b+1≤(a/q+m+1)*q:=by nlinarith only [h2,h5]
    have h7: (a/q+m+1)*q≤a+(m+1)*q:=by nlinarith only [h1]
    have h8:=h6.trans h7
    have h9: (m+1)*q≤q*(m+2):=by nlinarith
    omega
  have hq4:q^4≤p:=by
    by_cases hz:b=0
    · simp [q,ordinalStep,hz];omega
    · exact (step_fourth_le b (by omega)).trans hb
  have hqR:(q:ℝ)≤(p:ℝ)^(1/4:ℝ):=by
    have hq4R:(q:ℝ)^4≤p:=by exact_mod_cast hq4
    have h:=Real.rpow_le_rpow (show (0:ℝ)≤(q:ℝ)^4 by positivity) hq4R (show (0:ℝ)≤1/4 by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (show (0:ℝ)≤q by positivity)] at h
    norm_num at h
    exact h
  have hc: (O.card:ℝ)≤(q:ℝ)*(m+2:ℝ):=by exact_mod_cast hcard.trans hineq
  have hm0:(0:ℝ)≤(m+2:ℝ):=by positivity
  have hh:=mul_le_mul_of_nonneg_right hqR hm0
  have hh':(O.card:ℝ)≤(m+2:ℝ)*(p:ℝ)^(1/4:ℝ):=by nlinarith
  exact hO'.trans (by simpa [m] using mul_le_mul_of_nonneg_right hh' hlog.le)

#print axioms reserve_interval_from_pnt
end Erdos287.FreeLayerLift.TopMenuFamily
