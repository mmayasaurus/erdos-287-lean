import FiniteShortPrimeShell
import GapLogDefect
open scoped BigOperators
namespace Erdos287
/-- Lower integral estimate, without asymptotic approximations. -/
theorem shifted_harmonic_log_lower (a M:ℕ) (ha:a≤M) :
    Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1)≤
      ∑ i∈Finset.Ico a M,1/((i:ℝ)+1) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a+(n+1)=a+n+1 by omega,Finset.sum_Ico_succ_top (by omega)]
    have hp:0<((a+n:ℕ):ℝ)+1:=by positivity
    have hq:0<((a+n:ℕ):ℝ)+2:=by positivity
    have he:=Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at he
    have hf:(((a+n:ℕ):ℝ)+2)/(((a+n:ℕ):ℝ)+1)-1=1/(((a+n:ℕ):ℝ)+1):=by field_simp;ring
    rw [hf] at he
    push_cast at he ih ⊢
    have hie:=ih (by omega)
    rw [show (a:ℝ)+(n:ℝ)+1+1=(a:ℝ)+(n:ℝ)+2 by ring]
    linarith [hie]
/-- Explicit shrinking shell in logarithmic scale. All prime occurrence
assumptions remain explicit; the finite bridge is kernel checked. -/
theorem finite_short_prime_log_shell (a M h:ℕ) (ys:List ℕ)
    (hx:Counterexample (a::ys)) (hm:(a::ys).getLast (by simp)=M)
    (hM:64≤M) (hh:16*(h+1)≤M)
    (E:Finset ℕ) (hE:64*E.card≤M)
    (hbad:∀ u, M/4≤u→u≤M→
      (∀ p,u≤p→p≤u+h→¬p.Prime)→u∈E):
    Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1)+1/(32*((h:ℝ)+1))≤2 := by
  have hfrac:=finite_short_prime_shell a M h ys hx hm hM hh E hE hbad
  have hreal:=Rat.cast_le (K:=ℝ).mpr hfrac
  push_cast at hreal
  have hab:a≤M:=by have := counterexample_endpoint_bounds a M ys hx hm;omega
  have hl:=shifted_harmonic_log_lower a M hab
  linarith
#print axioms shifted_harmonic_log_lower
#print axioms finite_short_prime_log_shell
end Erdos287

