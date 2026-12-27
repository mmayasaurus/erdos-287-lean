module
public import W909
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w910P : Nat := 70459878737
def w910H : Nat := w910P^315
def w910N : Nat := 2*w910H
def w910Q : Nat := w910N+1
def w910U : Nat := 13590*(w910N/5000)
private theorem w910BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w910BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w910BasePrime3187 : Nat.Prime 3187 := by norm_num
private theorem w910BasePrime106291 : Nat.Prime 106291 := by norm_num
private theorem w910BasePrime70459878737 : Nat.Prime 70459878737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(13,1),(3187,1),(106291,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w910BasePrime2 | exact w910BasePrime13 | exact w910BasePrime3187 | exact w910BasePrime106291
  · decide +kernel
theorem w910PrimeP : w910P.Prime := w910BasePrime70459878737
theorem w910PrimeQ : w910Q.Prime :=
  prime_power_pocklington_fast w910P 315 w910Q 2 w910PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w910Window : intervalExcluded (w910N+1) w910U :=
  prime_power_adjacent_window w910P 314 w910Q w910N w910U 5 2
    w910PrimeP w910PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w910Complete : intervalExcluded 2 w910U :=
  intervalExcluded_join _ _ _ _ w909Complete w910Window (by decide +kernel)
theorem gap_at_least_three_w910 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w910U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w910Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w910PrimeQ
#print axioms w910Window
#print axioms gap_at_least_three_w910
end Erdos287
