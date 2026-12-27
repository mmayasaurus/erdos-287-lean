import ShortPrimeLogShell
import Mathlib.NumberTheory.LSeries.WeakPNT
open Filter
namespace Erdos287
/-- Ordinary weak PNT is enough to remove the finite exceptional-start
hypothesis for any fixed relative interval width. This is not a
uniform quantitative short-interval prime theorem. -/
theorem eventual_prime_grid_empty (k:ℕ) (hk:32≤k):
    ∃ B:ℕ,∀ M≥B,∀ u:ℕ,M/4≤u→u≤M→
      ∃ p:ℕ,p.Prime∧u≤p∧p≤u+(M/k+1) := by
  have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hε:0<(1:ℝ)/(2*k):=by positivity
  have H:=tendsto_natCast_atTop_atTop.eventually (Nat.eventually_exists_prime_mem_Ioc hε)
  rw [eventually_atTop] at H
  obtain ⟨B,hB⟩:=H
  refine ⟨4*B,?_⟩
  intro M hM u h1 h2
  have hu:B≤u:=by omega
  obtain ⟨p,hp,hl,hr⟩:=hB u hu
  have hl':u≤p:=by exact_mod_cast (le_of_lt hl)
  have hr':(p:ℝ)≤(u:ℝ)+(M/k+1:ℕ):=by
    have hcast:(u:ℝ)≤M:=by exact_mod_cast h2
    have hmul:M<(M/k+1)*k:=by
      have hdiv:=Nat.mod_add_div M k
      have hmod:=Nat.mod_lt M (show 0<k by omega)
      nlinarith
    have hmulR:(M:ℝ)<((M/k+1:ℕ):ℝ)*k:=by exact_mod_cast hmul
    have hfrac:(u:ℝ)/(2*k)≤(M/k+1:ℕ):=by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (show 0≤((M/k+1:ℕ):ℝ) by positivity) hkR.le]
    calc
      _≤(1+1/(2*(k:ℝ)))*(u:ℝ):=hr
      _=(u:ℝ)+(u:ℝ)/(2*k):=by ring
      _≤_:=by linarith
  exact ⟨p,hp,hl',by exact_mod_cast hr'⟩

/-- Every fixed constant multiple of the discrete 1/M shell margin
eventually holds (for hypothetical counterexamples), unconditionally
using Mathlib weak PNT. No uniform growing rate is asserted. -/
theorem eventual_fixed_log_shell (k:ℕ) (hk:32≤k):
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ ys:List ℕ,
      Counterexample (a::ys)→(a::ys).getLast (by simp)=M→
      Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1)+(k:ℝ)/(64*M)≤2 := by
  obtain ⟨B,hB⟩:=eventual_prime_grid_empty k hk
  refine ⟨max B (max 64 (2*k)),?_⟩
  intro M hM a ys hx hm
  have hMB:B≤M:=le_trans (le_max_left _ _) hM
  have hM64:64≤M:=le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hMk:2*k≤M:=le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
  let h:=M/k+1
  have hmul:M/k*k≤M:=Nat.div_mul_le_self _ _
  have hH:16*(h+1)≤M:=by
    dsimp [h]
    nlinarith
  have hh:=finite_short_prime_log_shell a M h ys hx hm hM64 hH ∅ (by simp) (by
    intro u hu hU hn
    obtain ⟨p,hp,hl,hr⟩:=hB M hMB u hu hU
    exact False.elim (hn p hl hr hp))
  have hMq:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hkq:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hmulR:((M/k:ℕ):ℝ)*k≤M:=by exact_mod_cast hmul
  have hMkR:2*(k:ℝ)≤M:=by exact_mod_cast hMk
  have hle:(k:ℝ)/(64*M)≤1/(32*((h:ℝ)+1)):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    dsimp [h]
    push_cast
    nlinarith
  linarith
#print axioms eventual_prime_grid_empty
#print axioms eventual_fixed_log_shell
end Erdos287

