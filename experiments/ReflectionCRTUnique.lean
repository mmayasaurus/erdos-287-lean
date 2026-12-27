import ReflectionShortExact
import ActualCofactorSieve
open scoped BigOperators
namespace Erdos287

/-- A prescribed set of reflection centers and oriented contacts
determines an alternating affine expression for every site. -/
def reflectPath : List (ℤ×ℤ)→ℤ→ℤ
  | [],x=>x
  | (Q,δ)::L,x=>reflectPath L (Q-x+δ)

theorem reflect_path_diff_dvd (L:List (ℤ×ℤ)) (x y p:ℤ)
    (h:p∣reflectPath L x-reflectPath L y):
    p∣x-y:=by
  induction L generalizing x y with
  | nil=>exact h
  | cons z L ih =>
    have hh:=ih (z.1-x+z.2) (z.1-y+z.2) h
    have he:z.1-x+z.2-(z.1-y+z.2)=-(x-y):=by ring
    rw [he] at hh
    exact dvd_neg.mp hh

/-- Uniqueness of a candidate starting site after prescribed
reflections: all participating primes divide the difference,
so if their product exceeds M there can be at most one start. -/
theorem reflection_path_crt_unique (P:Finset ℕ) (L:ℕ→List (ℤ×ℤ)) (x y M:ℕ)
    (hp:∀ p∈P,p.Prime) (hx:x≤M) (hy:y≤M)
    (hd: M<∏ p∈P,p)
    (hX:∀ p∈P,(p:ℤ)∣reflectPath (L p) x)
    (hY:∀ p∈P,(p:ℤ)∣reflectPath (L p) y):x=y:=by
  have h:∀ p∈P,(p:ℤ)∣(x:ℤ)-y:=by
    intro p hp'
    exact reflect_path_diff_dvd (L p) x y p (dvd_sub (hX p hp') (hY p hp'))
  have hn:∀ p∈P,p∣((x:ℤ)-y).natAbs:=by
    intro p hp'
    exact Int.natCast_dvd.mp (h p hp')
  have hdv: (∏ p∈P,p)∣((x:ℤ)-y).natAbs:=(prime_product_dvd_iff P _ hp).mpr hn
  by_contra hne
  have habs:0<((x:ℤ)-y).natAbs:=by
    apply Int.natAbs_pos.mpr
    exact sub_ne_zero.mpr (by exact_mod_cast hne)
  have hle:((x:ℤ)-y).natAbs≤M:=by
    rw [←Int.ofNat_le,Int.natCast_natAbs,abs_le]
    constructor <;> omega
  exact (not_le_of_gt hd) ((Nat.le_of_dvd habs hdv).trans hle)
#print axioms reflect_path_diff_dvd
#print axioms reflection_path_crt_unique
end Erdos287
