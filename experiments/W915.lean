module
public import W914
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w915P : Nat := 5035577
def w915H : Nat := w915P^510
def w915N : Nat := 4*w915H
def w915Q : Nat := w915N+1
def w915U : Nat := 13590*(w915N/5000)
private theorem w915BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w915BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w915BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w915BasePrime6917 : Nat.Prime 6917 := by norm_num
private theorem w915BasePrime5035577 : Nat.Prime 5035577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(13,1),(6917,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w915BasePrime2 | exact w915BasePrime7 | exact w915BasePrime13 | exact w915BasePrime6917
  · decide +kernel
theorem w915PrimeP : w915P.Prime := w915BasePrime5035577
theorem w915PrimeQ : w915Q.Prime :=
  prime_power_pocklington_fast w915P 510 w915Q 2 w915PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w915Window : intervalExcluded (w915N+1) w915U :=
  prime_power_adjacent_window w915P 509 w915Q w915N w915U 10 2
    w915PrimeP w915PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w915Complete : intervalExcluded 2 w915U :=
  intervalExcluded_join _ _ _ _ w914Complete w915Window (by decide +kernel)
theorem gap_at_least_three_w915 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w915U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w915Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w915PrimeQ
#print axioms w915Window
#print axioms gap_at_least_three_w915
end Erdos287
