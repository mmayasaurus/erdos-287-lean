import ThreeCofactorMass
import HarmonicMassBracket
open scoped BigOperators
namespace Erdos287
/-- The exact three-family forbidden reciprocal mass improves the
lower necessary endpoint ratio. No asymptotic prime input is assumed. -/
theorem three_cofactor_log_lower (a M:ℕ) (ys:List ℕ)
    (hx:Counterexample (a::ys)) (hm:(a::ys).getLast (by simp)=M)
    (hM:48≤M) (P Q R:Finset ℕ)
    (hP:∀ p∈P,p.Prime∧M<2*p∧p≤M)
    (hQ:∀ p∈Q,p.Prime∧M<4*p∧2*p≤M)
    (hR:∀ p∈R,p.Prime∧M<4*p∧3*p≤M) :
    1+(∑ p∈P,1/(p:ℝ))+(∑ p∈Q,1/(2*(p:ℝ)))+
      (∑ p∈R,1/(3*(p:ℝ)))≤Real.log (M:ℝ)-Real.log (a:ℝ)+1/(a:ℝ) := by
  have H:=three_cofactor_tail_mass a M ys hx hm hM P Q R hP hQ hR
  have HR:=Rat.cast_le (K:=ℝ).mpr H
  push_cast at HR
  have ha:0<a:=by have:=hx.2.1 a (by simp);omega
  have ham:a≤M:=by have:=counterexample_endpoint_bounds a M ys hx hm;omega
  have hh:=full_interval_log_upper a M ha ham
  simp only [one_div] at HR ⊢
  linarith
#print axioms three_cofactor_log_lower
end Erdos287

