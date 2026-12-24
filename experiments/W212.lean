module
public import W211
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w212P : Nat := 14750243093
def w212H : Nat := w212P^323
def w212N : Nat := 6*w212H
def w212Q : Nat := w212N+1
def w212U : Nat := 13590*(w212N/5000)
private theorem w212BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w212BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w212BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w212BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w212BasePrime1291 : Nat.Prime 1291 := by norm_num
private theorem w212BasePrime1831 : Nat.Prime 1831 := by norm_num
private theorem w212BasePrime283658521 : Nat.Prime 283658521 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,3),(3,1),(5,1),(1291,1),(1831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w212BasePrime2 | exact w212BasePrime3 | exact w212BasePrime5 | exact w212BasePrime1291 | exact w212BasePrime1831
  · decide +kernel
private theorem w212BasePrime14750243093 : Nat.Prime 14750243093 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(283658521,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w212BasePrime2 | exact w212BasePrime13 | exact w212BasePrime283658521
  · decide +kernel
theorem w212PrimeP : w212P.Prime := w212BasePrime14750243093
theorem w212PrimeQ : w212Q.Prime :=
  prime_power_pocklington_fast w212P 323 w212Q 2 w212PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w212Window : intervalExcluded (w212N+1) w212U :=
  prime_power_adjacent_window w212P 322 w212Q w212N w212U 16 2
    w212PrimeP w212PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w212Complete : intervalExcluded 2 w212U :=
  intervalExcluded_join _ _ _ _ w211Complete w212Window (by decide +kernel)
theorem gap_at_least_three_w212 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w212U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w212Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w212PrimeQ
#print axioms w212Window
#print axioms gap_at_least_three_w212
end Erdos287
