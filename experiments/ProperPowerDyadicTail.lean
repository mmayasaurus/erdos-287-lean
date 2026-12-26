import ProperPowerHeightBudget
import EventuallyDyadicBudget
open Filter
open scoped BigOperators
namespace Erdos287

/-- Rows above the M^(11/20) carrier cutoff have height
    with twentieth power bounded by M^9. -/
theorem high_proper_power_height (M d:ℕ) (hM:0<M) (hd:0<d)
    (hh:M^11<d^20) : (M/d)^20≤M^9 := by
  have h := Nat.pow_le_pow_left (Nat.div_mul_le_self M d) 20
  rw [mul_pow] at h
  by_contra! hbad
  have h' := Nat.mul_lt_mul_of_pos_right hbad (show 0<d^20 by positivity)
  have h'' := Nat.mul_lt_mul_of_pos_left hh (show 0<M^9 by positivity)
  have he : M^9*M^11=M^20 := by rw [←pow_add]
  rw [he] at h''
  omega

theorem proper_power_dyadic_budget (P:Finset ℕ) (M B:ℕ)
    (hM:0<M) (hB:B=Nat.log 2 M)
    (hP:∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M)
    (hh:∀ d∈P,M^11<d^20) :
    2^(B/20)*(∑ d∈P,M/d)≤8*B*M := by
  let A := 2^(B/2+1)
  let T := 2^((9*(B+1))/20+1)
  have hlow : 2^B≤M := by rw [hB]; exact Nat.pow_log_le_self 2 hM.ne'
  have hhi : M<2^(B+1) := by rw [hB]; exact Nat.lt_pow_succ_log_self (by decide:1<2) M
  have hA : Nat.sqrt M≤A := by
    have hp : M<A^2 := by
      dsimp [A]
      rw [←pow_mul]
      exact hhi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.sqrt_lt'.mpr hp).le
  have hT : ∀ d∈P,M/d≤T := by
    intro d hd
    obtain ⟨p,e,hp,he,heq,hdM⟩ := hP d hd
    have hdpos : 0<d := by rw [heq]; positivity
    have hbound := high_proper_power_height M d hM hdpos (hh d hd)
    have hpw : M^9≤T^20 := calc
      _≤(2^(B+1))^9 := Nat.pow_le_pow_left hhi.le _
      _≤_ := by
        dsimp [T]
        rw [←pow_mul,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.pow_le_pow_iff_left (by decide:20≠0)).mp (hbound.trans hpw)
  have hsum := proper_power_height_budget P M A B T hA (by omega) hP hT
  have hexp : B/20+(B/2+1)+((9*(B+1))/20+1)≤B+3 := by omega
  calc
    _≤2^(B/20)*(A*B*T) := Nat.mul_le_mul_left _ hsum
    _=B*2^(B/20+(B/2+1)+((9*(B+1))/20+1)) := by dsimp [A,T]; rw [pow_add,pow_add]; ring
    _≤B*2^(B+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
    _=8*B*2^B := by rw [pow_add]; norm_num; ring
    _≤8*B*M := Nat.mul_le_mul_left _ hlow

/-- For arbitrary fixed tolerance, proper-power rows have negligible
    total height at sufficiently large dyadic scale. -/
theorem eventually_proper_power_budget (Q:ℕ) :
    ∀ᶠ B:ℕ in atTop,∀ (P:Finset ℕ) (M:ℕ),0<M→B=Nat.log 2 M→
    (∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M)→
    (∀ d∈P,M^11<d^20)→Q*(∑ d∈P,M/d)≤M := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_poly_le_dyadic (160*(Q:ℝ)) 1 (by positivity))
  filter_upwards [eventually_ge_atTop (20*K)] with B hB
  intro P M hM hlog hP hh
  have hBk : K≤B/20 := by omega
  have h := hK (B/20) hBk
  simp only [pow_one] at h
  have hB' : B≤20*(B/20+1) := by omega
  have hr : (8*B*Q:ℕ)≤2^(B/20) := by
    have hcast : ((8*B*Q:ℕ):ℝ)≤(2:ℝ)^(B/20) := by
      push_cast
      have hh := mul_le_mul_of_nonneg_right (show (B:ℝ)≤20*((B/20:ℕ):ℝ)+20 by
        exact_mod_cast (by omega : B≤20*(B/20)+20)) (show (0:ℝ)≤Q by positivity)
      nlinarith
    exact_mod_cast hcast
  have hsum := proper_power_dyadic_budget P M B hM hlog hP hh
  have hpow : 0<2^(B/20) := by positivity
  apply Nat.le_of_mul_le_mul_left (c:=2^(B/20)) _ hpow
  calc
    _=Q*(2^(B/20)*(∑ d∈P,M/d)) := by ring
    _≤Q*(8*B*M) := Nat.mul_le_mul_left _ hsum
    _=(8*B*Q)*M := by ring
    _≤_ := Nat.mul_le_mul_right _ hr
#print axioms high_proper_power_height
#print axioms proper_power_dyadic_budget
#print axioms eventually_proper_power_budget
end Erdos287
