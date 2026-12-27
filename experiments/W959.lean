module
public import W958
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w959P : Nat := 7504792277
def w959H : Nat := w959P^347
def w959N : Nat := 6*w959H
def w959Q : Nat := w959N+1
def w959U : Nat := 13590*(w959N/5000)
private theorem w959BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w959BasePrime199 : Nat.Prime 199 := by norm_num
private theorem w959BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w959BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w959BasePrime34919 : Nat.Prime 34919 := by norm_num
private theorem w959BasePrime9428131 : Nat.Prime 9428131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,3),(5,1),(34919,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w959BasePrime2 | exact w959BasePrime3 | exact w959BasePrime5 | exact w959BasePrime34919
  · decide +kernel
private theorem w959BasePrime7504792277 : Nat.Prime 7504792277 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(199,1),(9428131,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w959BasePrime2 | exact w959BasePrime199 | exact w959BasePrime9428131
  · decide +kernel
theorem w959PrimeP : w959P.Prime := w959BasePrime7504792277
theorem w959PrimeQ : w959Q.Prime :=
  prime_power_pocklington_fast w959P 347 w959Q 2 w959PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w959Window : intervalExcluded (w959N+1) w959U :=
  prime_power_adjacent_window w959P 346 w959Q w959N w959U 16 2
    w959PrimeP w959PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w959Complete : intervalExcluded 2 w959U :=
  intervalExcluded_join _ _ _ _ w958Complete w959Window (by decide +kernel)
theorem gap_at_least_three_w959 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w959U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w959Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w959PrimeQ
#print axioms w959Window
#print axioms gap_at_least_three_w959
end Erdos287
