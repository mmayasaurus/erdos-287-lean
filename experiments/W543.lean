module
public import W542
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w543P : Nat := 10615456389403
def w543H : Nat := w543P^257
def w543N : Nat := 4*w543H
def w543Q : Nat := w543N+1
def w543U : Nat := 13590*(w543N/5000)
private theorem w543BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w543BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w543BasePrime2213 : Nat.Prime 2213 := by norm_num
private theorem w543BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w543BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w543BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w543BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w543BasePrime266492353 : Nat.Prime 266492353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,1),(7,1),(23,1),(37,1),(233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w543BasePrime2 | exact w543BasePrime3 | exact w543BasePrime7 | exact w543BasePrime23 | exact w543BasePrime37 | exact w543BasePrime233
  · decide +kernel
private theorem w543BasePrime10615456389403 : Nat.Prime 10615456389403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(2213,1),(266492353,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w543BasePrime2 | exact w543BasePrime3 | exact w543BasePrime2213 | exact w543BasePrime266492353
  · decide +kernel
theorem w543PrimeP : w543P.Prime := w543BasePrime10615456389403
theorem w543PrimeQ : w543Q.Prime :=
  prime_power_pocklington_fast w543P 257 w543Q 2 w543PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w543Window : intervalExcluded (w543N+1) w543U :=
  prime_power_adjacent_window w543P 256 w543Q w543N w543U 10 2
    w543PrimeP w543PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w543Complete : intervalExcluded 2 w543U :=
  intervalExcluded_join _ _ _ _ w542Complete w543Window (by decide +kernel)
theorem gap_at_least_three_w543 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w543U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w543Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w543PrimeQ
#print axioms w543Window
#print axioms gap_at_least_three_w543
end Erdos287
