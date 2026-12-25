module
public import W355
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w356P : Nat := 1278779
def w356H : Nat := w356P^543
def w356N : Nat := 2*w356H
def w356Q : Nat := w356N+1
def w356U : Nat := 13590*(w356N/5000)
private theorem w356BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w356BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w356BasePrime2017 : Nat.Prime 2017 := by norm_num
private theorem w356BasePrime1278779 : Nat.Prime 1278779 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(317,1),(2017,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w356BasePrime2 | exact w356BasePrime317 | exact w356BasePrime2017
  · decide +kernel
theorem w356PrimeP : w356P.Prime := w356BasePrime1278779
theorem w356PrimeQ : w356Q.Prime :=
  prime_power_pocklington_fast w356P 543 w356Q 2 w356PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w356Window : intervalExcluded (w356N+1) w356U :=
  prime_power_adjacent_window w356P 542 w356Q w356N w356U 5 2
    w356PrimeP w356PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w356Complete : intervalExcluded 2 w356U :=
  intervalExcluded_join _ _ _ _ w355Complete w356Window (by decide +kernel)
theorem gap_at_least_three_w356 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w356U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w356Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w356PrimeQ
#print axioms w356Window
#print axioms gap_at_least_three_w356
end Erdos287
