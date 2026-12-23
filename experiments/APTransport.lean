module
public import Mathlib.Data.Nat.Prime.Basic
public import SplitDenominators
public import CellDivisorSpan
@[expose] public section
namespace Erdos287
/-- A prime dividing exactly one denominator of a triple survives
in its reduced reciprocal denominator. -/
theorem triple_prime_survives (a b c p : ℕ) (hp : p.Prime)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hpa : p∣a) (hpb : ¬p∣b) (hpc : ¬p∣c) :
    p ∣ (unitSum [a,b,c]).den := by
  have hn : ¬ p ∣ numer [a,b,c] := by
    have hbc := hp.not_dvd_mul hpb hpc
    have hab : p∣a*b := dvd_mul_of_dvd_left hpa _
    have hac : p∣a*c := dvd_mul_of_dvd_left hpa _
    have hrest : p∣a*(c+b) := dvd_mul_of_dvd_left hpa _
    simp [numer,denom]
    exact fun h => hbc ((Nat.dvd_add_iff_left hrest).mpr h)
  have hd : p∣denom [a,b,c] := by
    simp [denom]
    exact dvd_mul_of_dvd_left hpa _
  have hpos : ∀ d ∈ [a,b,c], 0<d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro d h
    rcases h with rfl|rfl|rfl <;> assumption
  rw [unitSum_divInt _ hpos, Rat.divInt_ofNat,
    ← Rat.normalize_eq_mkRat (Nat.ne_of_gt (denom_pos _ hpos)), Rat.normalize_eq]
  simp only [Int.natAbs_natCast]
  have hcop : ¬p∣(numer [a,b,c]).gcd (denom [a,b,c]) :=
    fun h => hn (dvd_trans h (Nat.gcd_dvd_left _ _))
  have hmul : (denom [a,b,c] / (numer [a,b,c]).gcd (denom [a,b,c])) *
      (numer [a,b,c]).gcd (denom [a,b,c]) = denom [a,b,c] :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd' : p ∣ (denom [a,b,c] / (numer [a,b,c]).gcd (denom [a,b,c])) * (numer [a,b,c]).gcd (denom [a,b,c]) := by rw [hmul]; exact hd
  exact (hp.dvd_mul.mp hd').resolve_right hcop

/-- Thus if the triple and all other denominators sum to one, the
same prime must divide the common multiple of the other sites. -/
theorem triple_prime_transported (a b c p L : ℕ) (ys : List ℕ)
    (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hpa : p∣a) (hpb : ¬p∣b) (hpc : ¬p∣c)
    (hL : 0<L) (hy : ∀ d∈ys, 0<d ∧ d∣L)
    (he : unitSum ([a,b,c]++ys)=1) : p∣L := by
  have hs := triple_prime_survives a b c p hp ha hb hc hpa hpb hpc
  rw [split_reduced_den_equal [a,b,c] ys he] at hs
  exact dvd_trans hs (reduced_den_divides_common_multiple ys L hL
    (fun d hd => (hy d hd).1) (fun d hd => (hy d hd).2))

#print axioms triple_prime_survives
#print axioms triple_prime_transported
end Erdos287
