module
public import W1303
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1304P : Nat := 1363488703
def w1304H : Nat := w1304P^382
def w1304N : Nat := 4*w1304H
def w1304Q : Nat := w1304N+1
def w1304U : Nat := 13590*(w1304N/5000)
private theorem w1304BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1304BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1304BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1304BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1304BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1304BasePrime2539 : Nat.Prime 2539 := by norm_num
private theorem w1304BasePrime1363488703 : Nat.Prime 1363488703 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(37,1),(41,1),(59,1),(2539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1304BasePrime2 | exact w1304BasePrime3 | exact w1304BasePrime37 | exact w1304BasePrime41 | exact w1304BasePrime59 | exact w1304BasePrime2539
  · decide +kernel
theorem w1304PrimeP : w1304P.Prime := w1304BasePrime1363488703
theorem w1304PrimeQ : w1304Q.Prime :=
  prime_power_pocklington_fast w1304P 382 w1304Q 2 w1304PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1304Window : intervalExcluded (w1304N+1) w1304U :=
  prime_power_adjacent_window w1304P 381 w1304Q w1304N w1304U 10 2
    w1304PrimeP w1304PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1304Complete : intervalExcluded 2 w1304U :=
  intervalExcluded_join _ _ _ _ w1303Complete w1304Window (by decide +kernel)
theorem gap_at_least_three_w1304 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1304U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1304Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1304PrimeQ
#print axioms w1304Window
#print axioms gap_at_least_three_w1304
end Erdos287
