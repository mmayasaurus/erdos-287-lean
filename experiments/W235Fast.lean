module
public import W234
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w235FastP : Nat := 11545301
def w235FastH : Nat := w235FastP^466
def w235FastN : Nat := 2*w235FastH
def w235FastQ : Nat := w235FastN-1
def w235FastU : Nat := 13590*(w235FastQ/5000)
private theorem w235FastBasePrime2 : Nat.Prime 2 := by norm_num
private theorem w235FastBasePrime5 : Nat.Prime 5 := by norm_num
private theorem w235FastBasePrime13 : Nat.Prime 13 := by norm_num
private theorem w235FastBasePrime83 : Nat.Prime 83 := by norm_num
private theorem w235FastBasePrime107 : Nat.Prime 107 := by norm_num
private theorem w235FastBasePrime11545301 : Nat.Prime 11545301 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(5,2),(13,1),(83,1),(107,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w235FastBasePrime2 | exact w235FastBasePrime5 | exact w235FastBasePrime13 | exact w235FastBasePrime83 | exact w235FastBasePrime107
  · decide +kernel
theorem w235FastPrimeP : w235FastP.Prime := w235FastBasePrime11545301
theorem w235FastPrimeQ : w235FastQ.Prime :=
  companion_pair_pocklington w235FastP 466 w235FastQ w235FastN 5 10935 w235FastPrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w235FastWindow : intervalExcluded (w235FastQ+1) w235FastU :=
  prime_power_adjacent_window_both w235FastQ 0 w235FastP 465 w235FastQ w235FastU 2 5
    w235FastPrimeQ w235FastPrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w235FastComplete : intervalExcluded 2 w235FastU :=
  intervalExcluded_join _ _ _ _ w234Complete w235FastWindow (by decide +kernel)
theorem gap_at_least_three_w235Fast (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w235FastU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w235FastComplete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w235FastPrimeQ
#print axioms w235FastWindow
#print axioms gap_at_least_three_w235Fast
end Erdos287
