module
public import W938
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w939P : Nat := 1520553691913
def w939H : Nat := w939P^281
def w939N : Nat := 2*w939H
def w939Q : Nat := w939N+1
def w939U : Nat := 13590*(w939N/5000)
private theorem w939BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w939BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w939BasePrime727 : Nat.Prime 727 := by norm_num
private theorem w939BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w939BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w939BasePrime1249 : Nat.Prime 1249 := by norm_num
private theorem w939BasePrime9015283 : Nat.Prime 9015283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(401,1),(1249,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w939BasePrime2 | exact w939BasePrime3 | exact w939BasePrime401 | exact w939BasePrime1249
  · decide +kernel
private theorem w939BasePrime1520553691913 : Nat.Prime 1520553691913 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(29,1),(727,1),(9015283,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w939BasePrime2 | exact w939BasePrime29 | exact w939BasePrime727 | exact w939BasePrime9015283
  · decide +kernel
theorem w939PrimeP : w939P.Prime := w939BasePrime1520553691913
theorem w939PrimeQ : w939Q.Prime :=
  prime_power_pocklington_fast w939P 281 w939Q 2 w939PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w939Window : intervalExcluded (w939N+1) w939U :=
  prime_power_adjacent_window w939P 280 w939Q w939N w939U 5 2
    w939PrimeP w939PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w939Complete : intervalExcluded 2 w939U :=
  intervalExcluded_join _ _ _ _ w938Complete w939Window (by decide +kernel)
theorem gap_at_least_three_w939 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w939U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w939Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w939PrimeQ
#print axioms w939Window
#print axioms gap_at_least_three_w939
end Erdos287
