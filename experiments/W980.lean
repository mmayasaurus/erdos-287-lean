module
public import W979
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w980P : Nat := 326146763
def w980H : Nat := w980P^403
def w980N : Nat := 6*w980H
def w980Q : Nat := w980N+1
def w980U : Nat := 13590*(w980N/5000)
private theorem w980BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w980BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w980BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w980BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w980BasePrime18757 : Nat.Prime 18757 := by norm_num
private theorem w980BasePrime7090147 : Nat.Prime 7090147 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,3),(7,1),(18757,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w980BasePrime2 | exact w980BasePrime3 | exact w980BasePrime7 | exact w980BasePrime18757
  · decide +kernel
private theorem w980BasePrime326146763 : Nat.Prime 326146763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(23,1),(7090147,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w980BasePrime2 | exact w980BasePrime23 | exact w980BasePrime7090147
  · decide +kernel
theorem w980PrimeP : w980P.Prime := w980BasePrime326146763
theorem w980PrimeQ : w980Q.Prime :=
  prime_power_pocklington_fast w980P 403 w980Q 2 w980PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w980Window : intervalExcluded (w980N+1) w980U :=
  prime_power_adjacent_window w980P 402 w980Q w980N w980U 16 2
    w980PrimeP w980PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w980Complete : intervalExcluded 2 w980U :=
  intervalExcluded_join _ _ _ _ w979Complete w980Window (by decide +kernel)
theorem gap_at_least_three_w980 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w980U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w980Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w980PrimeQ
#print axioms w980Window
#print axioms gap_at_least_three_w980
end Erdos287
