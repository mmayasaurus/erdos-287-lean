module
public import W1647
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1648P : Nat := 5055793
def w1648H : Nat := w1648P^530
def w1648N : Nat := 4*w1648H
def w1648Q : Nat := w1648N+1
def w1648U : Nat := 13590*(w1648N/5000)
private theorem w1648BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1648BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1648BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1648BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1648BasePrime367 : Nat.Prime 367 := by norm_num
private theorem w1648BasePrime5055793 : Nat.Prime 5055793 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(7,1),(41,1),(367,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1648BasePrime2 | exact w1648BasePrime3 | exact w1648BasePrime7 | exact w1648BasePrime41 | exact w1648BasePrime367
  · decide +kernel
theorem w1648PrimeP : w1648P.Prime := w1648BasePrime5055793
theorem w1648PrimeQ : w1648Q.Prime :=
  prime_power_pocklington_fast w1648P 530 w1648Q 2 w1648PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1648Window : intervalExcluded (w1648N+1) w1648U :=
  prime_power_adjacent_window w1648P 529 w1648Q w1648N w1648U 10 2
    w1648PrimeP w1648PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1648Complete : intervalExcluded 2 w1648U :=
  intervalExcluded_join _ _ _ _ w1647Complete w1648Window (by decide +kernel)
theorem gap_at_least_three_w1648 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1648U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1648Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1648PrimeQ
#print axioms w1648Window
#print axioms gap_at_least_three_w1648
end Erdos287
