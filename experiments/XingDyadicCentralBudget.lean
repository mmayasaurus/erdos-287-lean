import XingRelativeGaussianProduct
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- At the dyadic benchmark the entire remaining central band satisfies
the relative cubic error budget. Frequencies are no larger than 2^(7h/4). -/
theorem xing_dyadic_central_budget (h:ℕ) (hh:64≤h) (S:Finset ℕ)
    (hS:∀ n∈S,2^(3*h-1)≤n∧n≤2^(3*h))
    (f:ℤ) (hf:f.natAbs≤2^(7*h/4)):
    (∀ n∈S,|2*Real.pi*(f:ℝ)/n|≤1) ∧
    4*∑ n∈S,|2*Real.pi*(f:ℝ)/n|^3≤Real.log (3/2) := by
  let a:=3*h-1
  let b:=7*h/4
  have hpi:Real.pi≤4:=Real.pi_le_four
  have hfr:|(f:ℝ)|≤(2:ℝ)^b:=by
    rw [←Int.cast_abs]
    simpa [Int.natCast_natAbs] using (show (f.natAbs:ℝ)≤(2:ℝ)^b by exact_mod_cast hf)
  have hratio:∀ n∈S,|2*Real.pi*(f:ℝ)/n|≤(2:ℝ)^(b+3)/(2:ℝ)^a:=by
    intro n hn
    have hL:(2:ℝ)^a≤n:=by exact_mod_cast (hS n hn).1
    have hn0:(0:ℝ)<n:=lt_of_lt_of_le (by positivity) hL
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_pos Real.pi_pos,abs_of_pos hn0]
    have hnum:2*Real.pi*|(f:ℝ)|≤(2:ℝ)^(b+3):=by
      rw [pow_add];norm_num
      nlinarith [mul_le_mul hpi hfr (abs_nonneg _) (by positivity : (0:ℝ)≤4)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hL |>.trans' (div_le_div_of_nonneg_right hnum hn0.le)
  have hExp:b+3≤a:=by dsimp [a,b];omega
  have hle:(2:ℝ)^(b+3)/(2:ℝ)^a≤1:= (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact pow_le_pow_right₀ (by norm_num) hExp)
  refine ⟨fun n hn=>(hratio n hn).trans hle,?_⟩
  have hcard:S.card≤2^(3*h)+1:=by
    have hsub:S⊆Finset.range (2^(3*h)+1):=fun n hn=>Finset.mem_range.mpr (by have :=(hS n hn).2;omega)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hc:(S.card:ℝ)≤(2:ℝ)^(3*h+1):=by
    have hh':(S.card:ℝ)≤(2:ℝ)^(3*h)+1:=by exact_mod_cast hcard
    rw [pow_add,pow_one]
    have h1:(1:ℝ)≤(2:ℝ)^(3*h):=one_le_pow₀ (by norm_num)
    linarith
  have hsum:∑ n∈S,|2*Real.pi*(f:ℝ)/n|^3≤
      (S.card:ℝ)*((2:ℝ)^(b+3)/(2:ℝ)^a)^3:=by
    calc
      _≤∑ _n∈S,((2:ℝ)^(b+3)/(2:ℝ)^a)^3:=
        Finset.sum_le_sum fun n hn=>pow_le_pow_left₀ (abs_nonneg _) (hratio n hn) _
      _=_:=by simp
  have hbudget:4*(2:ℝ)^(3*h+1)*((2:ℝ)^(b+3)/(2:ℝ)^a)^3≤1/4:=by
    rw [div_pow,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have hexp:2+(3*h+1)+3*(b+3)+2≤3*a:=by dsimp [a,b];omega
    have hp:(2:ℝ)^(2+(3*h+1)+3*(b+3)+2)≤(2:ℝ)^(3*a):=pow_le_pow_right₀ (by norm_num) hexp
    rw [show 3*(b+3)=(b+3)*3 by omega,show 3*a=a*3 by omega,pow_add,pow_add,pow_add,pow_mul,pow_mul] at hp
    norm_num at hp
    nlinarith
  have hlog:(1/4:ℝ)≤Real.log (3/2):=by
    have hh:=Real.log_le_sub_one_of_pos (x:= (2/3:ℝ)) (by norm_num)
    rw [show (2/3:ℝ)=(3/2:ℝ)⁻¹ by norm_num,Real.log_inv] at hh
    linarith
  have hmul:=mul_le_mul_of_nonneg_right hc (show 0≤((2:ℝ)^(b+3)/(2:ℝ)^a)^3 by positivity)
  have hh:=hsum.trans hmul
  exact (by nlinarith : 4*∑ n∈S,|2*Real.pi*(f:ℝ)/n|^3≤1/4).trans hlog

#print axioms xing_dyadic_central_budget
end Erdos287
