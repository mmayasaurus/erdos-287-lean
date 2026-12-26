module
public import W742
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w743P : Nat := 2251817984329
def w743H : Nat := w743P^274
def w743N : Nat := 6*w743H
def w743Q : Nat := w743N+1
def w743U : Nat := 13590*(w743N/5000)
private theorem w743BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w743BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w743BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w743BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w743BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w743BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w743BasePrime827 : Nat.Prime 827 := by norm_num
private theorem w743BasePrime5524361 : Nat.Prime 5524361 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(5,1),(167,1),(827,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w743BasePrime2 | exact w743BasePrime5 | exact w743BasePrime167 | exact w743BasePrime827
  · decide +kernel
private theorem w743BasePrime44194889 : Nat.Prime 44194889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5524361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w743BasePrime2 | exact w743BasePrime5524361
  · decide +kernel
private theorem w743BasePrime2251817984329 : Nat.Prime 2251817984329 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,3),(3,1),(11,1),(193,1),(44194889,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w743BasePrime2 | exact w743BasePrime3 | exact w743BasePrime11 | exact w743BasePrime193 | exact w743BasePrime44194889
  · decide +kernel
theorem w743PrimeP : w743P.Prime := w743BasePrime2251817984329
theorem w743PrimeQ : w743Q.Prime :=
  prime_power_pocklington_fast w743P 274 w743Q 2 w743PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w743Window : intervalExcluded (w743N+1) w743U :=
  prime_power_adjacent_window w743P 273 w743Q w743N w743U 16 2
    w743PrimeP w743PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w743Complete : intervalExcluded 2 w743U :=
  intervalExcluded_join _ _ _ _ w742Complete w743Window (by decide +kernel)
theorem gap_at_least_three_w743 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w743U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w743Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w743PrimeQ
#print axioms w743Window
#print axioms gap_at_least_three_w743
end Erdos287
