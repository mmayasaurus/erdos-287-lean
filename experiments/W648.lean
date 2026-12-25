module
public import W647
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w648P : Nat := 5800531783
def w648H : Nat := w648P^345
def w648N : Nat := 4*w648H
def w648Q : Nat := w648N+1
def w648U : Nat := 13590*(w648N/5000)
private theorem w648BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w648BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w648BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w648BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w648BasePrime691 : Nat.Prime 691 := by norm_num
private theorem w648BasePrime1031 : Nat.Prime 1031 := by norm_num
private theorem w648BasePrime5800531783 : Nat.Prime 5800531783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(23,1),(59,1),(691,1),(1031,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w648BasePrime2 | exact w648BasePrime3 | exact w648BasePrime23 | exact w648BasePrime59 | exact w648BasePrime691 | exact w648BasePrime1031
  · decide +kernel
theorem w648PrimeP : w648P.Prime := w648BasePrime5800531783
theorem w648PrimeQ : w648Q.Prime :=
  prime_power_pocklington_fast w648P 345 w648Q 2 w648PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w648Window : intervalExcluded (w648N+1) w648U :=
  prime_power_adjacent_window w648P 344 w648Q w648N w648U 10 2
    w648PrimeP w648PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w648Complete : intervalExcluded 2 w648U :=
  intervalExcluded_join _ _ _ _ w647Complete w648Window (by decide +kernel)
theorem gap_at_least_three_w648 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w648U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w648Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w648PrimeQ
#print axioms w648Window
#print axioms gap_at_least_three_w648
end Erdos287
