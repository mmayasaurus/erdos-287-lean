import XingSmoothProductCofactor
import Mathlib.Data.Nat.Choose.Bounds
open scoped BigOperators
namespace Erdos287

/-- A variable-length prime product count has a uniform elementary lower
bound; no constant depending on the number of factors is hidden. -/
theorem xing_binomial_lower (n r:ℕ) (hr:0<r) :
    (((n+1-r:ℕ):ℚ)/(r:ℚ))^r≤(n.choose r:ℚ) := by
  have hf:((r.factorial:ℕ):ℚ)≤(r:ℚ)^r:=by exact_mod_cast Nat.factorial_le_pow r
  have hp:0<((r.factorial:ℕ):ℚ):=by positivity
  have hpr:0<(r:ℚ)^r:=by positivity
  calc
    _=((n+1-r:ℕ):ℚ)^r/(r:ℚ)^r:=by rw [div_pow]
    _≤((n+1-r:ℕ):ℚ)^r/r.factorial:=by
      exact div_le_div_of_nonneg_left (by positivity) hp hf
    _≤_:=Nat.pow_le_choose r n

theorem xing_smooth_band_lower (P:Finset ℕ) (q L U r:ℕ)
    (hr:0<r) (hq:q.Prime)
    (hP:∀ p∈P,p.Prime∧Odd p∧p≠q∧L≤p∧p≤U) :
    ∃ S:Finset ℕ,(((P.card+1-r:ℕ):ℚ)/(r:ℚ))^r≤(S.card:ℚ) ∧
      ∀ n∈S,0<n∧Odd n∧¬q∣n ∧ L^r≤n∧n≤U^r ∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤U) := by
  obtain ⟨S,hc,hS⟩:=xing_squarefree_product_band P q L U r hq hP
  exact ⟨S,by rw [hc]; exact xing_binomial_lower P.card r hr,hS⟩

#print axioms xing_binomial_lower
#print axioms xing_smooth_band_lower
end Erdos287
