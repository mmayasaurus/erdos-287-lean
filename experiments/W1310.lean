module
public import W1309
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1310P : Nat := 29869478309443
def w1310H : Nat := w1310P^259
def w1310N : Nat := 10*w1310H
def w1310Q : Nat := w1310N+1
def w1310U : Nat := 13590*(w1310N/5000)
private theorem w1310BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1310BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1310BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w1310BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w1310BasePrime6151 : Nat.Prime 6151 := by norm_num
private theorem w1310BasePrime11149 : Nat.Prime 11149 := by norm_num
private theorem w1310BasePrime29869478309443 : Nat.Prime 29869478309443 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(229,1),(317,1),(6151,1),(11149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1310BasePrime2 | exact w1310BasePrime3 | exact w1310BasePrime229 | exact w1310BasePrime317 | exact w1310BasePrime6151 | exact w1310BasePrime11149
  · decide +kernel
theorem w1310PrimeP : w1310P.Prime := w1310BasePrime29869478309443
theorem w1310PrimeQ : w1310Q.Prime :=
  prime_power_pocklington_fast w1310P 259 w1310Q 2 w1310PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1310Window : intervalExcluded (w1310N+1) w1310U :=
  prime_power_adjacent_window w1310P 258 w1310Q w1310N w1310U 27 2
    w1310PrimeP w1310PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1310Complete : intervalExcluded 2 w1310U :=
  intervalExcluded_join _ _ _ _ w1309Complete w1310Window (by decide +kernel)
theorem gap_at_least_three_w1310 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1310U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1310Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1310PrimeQ
#print axioms w1310Window
#print axioms gap_at_least_three_w1310
end Erdos287
