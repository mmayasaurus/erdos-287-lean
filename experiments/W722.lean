module
public import W721
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w722P : Nat := 245101741
def w722H : Nat := w722P^403
def w722N : Nat := 6*w722H
def w722Q : Nat := w722N+1
def w722U : Nat := 13590*(w722N/5000)
private theorem w722BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w722BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w722BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w722BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w722BasePrime314233 : Nat.Prime 314233 := by norm_num
private theorem w722BasePrime245101741 : Nat.Prime 245101741 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(13,1),(314233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w722BasePrime2 | exact w722BasePrime3 | exact w722BasePrime5 | exact w722BasePrime13 | exact w722BasePrime314233
  · decide +kernel
theorem w722PrimeP : w722P.Prime := w722BasePrime245101741
theorem w722PrimeQ : w722Q.Prime :=
  prime_power_pocklington_fast w722P 403 w722Q 2 w722PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w722Window : intervalExcluded (w722N+1) w722U :=
  prime_power_adjacent_window w722P 402 w722Q w722N w722U 16 2
    w722PrimeP w722PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w722Complete : intervalExcluded 2 w722U :=
  intervalExcluded_join _ _ _ _ w721Complete w722Window (by decide +kernel)
theorem gap_at_least_three_w722 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w722U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w722Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w722PrimeQ
#print axioms w722Window
#print axioms gap_at_least_three_w722
end Erdos287
