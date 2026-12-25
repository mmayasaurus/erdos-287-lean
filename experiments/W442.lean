module
public import W441
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w442P : Nat := 2683181
def w442H : Nat := w442P^518
def w442N : Nat := 6*w442H
def w442Q : Nat := w442N+1
def w442U : Nat := 13590*(w442N/5000)
private theorem w442BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w442BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w442BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w442BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w442BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w442BasePrime2683181 : Nat.Prime 2683181 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(19,1),(23,1),(307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w442BasePrime2 | exact w442BasePrime5 | exact w442BasePrime19 | exact w442BasePrime23 | exact w442BasePrime307
  · decide +kernel
theorem w442PrimeP : w442P.Prime := w442BasePrime2683181
theorem w442PrimeQ : w442Q.Prime :=
  prime_power_pocklington_fast w442P 518 w442Q 2 w442PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w442Window : intervalExcluded (w442N+1) w442U :=
  prime_power_adjacent_window w442P 517 w442Q w442N w442U 16 2
    w442PrimeP w442PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w442Complete : intervalExcluded 2 w442U :=
  intervalExcluded_join _ _ _ _ w441Complete w442Window (by decide +kernel)
theorem gap_at_least_three_w442 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w442U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w442Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w442PrimeQ
#print axioms w442Window
#print axioms gap_at_least_three_w442
end Erdos287
