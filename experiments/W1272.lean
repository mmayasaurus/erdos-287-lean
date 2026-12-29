module
public import W1271
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1272P : Nat := 32036204763403
def w1272H : Nat := w1272P^258
def w1272N : Nat := 4*w1272H
def w1272Q : Nat := w1272N+1
def w1272U : Nat := 13590*(w1272N/5000)
private theorem w1272BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1272BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1272BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1272BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1272BasePrime587 : Nat.Prime 587 := by norm_num
private theorem w1272BasePrime1951 : Nat.Prime 1951 := by norm_num
private theorem w1272BasePrime14479 : Nat.Prime 14479 := by norm_num
private theorem w1272BasePrime33163773047 : Nat.Prime 33163773047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(587,1),(1951,1),(14479,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1272BasePrime2 | exact w1272BasePrime587 | exact w1272BasePrime1951 | exact w1272BasePrime14479
  · decide +kernel
private theorem w1272BasePrime32036204763403 : Nat.Prime 32036204763403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(23,1),(33163773047,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1272BasePrime2 | exact w1272BasePrime3 | exact w1272BasePrime7 | exact w1272BasePrime23 | exact w1272BasePrime33163773047
  · decide +kernel
theorem w1272PrimeP : w1272P.Prime := w1272BasePrime32036204763403
theorem w1272PrimeQ : w1272Q.Prime :=
  prime_power_pocklington_fast w1272P 258 w1272Q 2 w1272PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1272Window : intervalExcluded (w1272N+1) w1272U :=
  prime_power_adjacent_window w1272P 257 w1272Q w1272N w1272U 10 2
    w1272PrimeP w1272PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1272Complete : intervalExcluded 2 w1272U :=
  intervalExcluded_join _ _ _ _ w1271Complete w1272Window (by decide +kernel)
theorem gap_at_least_three_w1272 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1272U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1272Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1272PrimeQ
#print axioms w1272Window
#print axioms gap_at_least_three_w1272
end Erdos287
