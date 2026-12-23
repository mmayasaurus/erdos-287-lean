module
public import OMACompleteMaxTight
public import OMAProth
public import OMAExtendedInterval
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w110P : Nat := 88156495402450504791940467227407105370226552106950187517465467488982705880156301374715605737257119887373971817292390923110253331380787662759480197949421412670692498736152056649859203767591042056602924338990*2^10140+1
def w110Q : Nat := 88106717595899149340335757759746231792942403856183981877986379139186555283950679521878386309963355279871219715758064333091557536162616692876499124997445454786632254524556262151468543573481730344543860011300*2^10140+1
def w110N : Nat := 1770*w110P
def w110U : Nat := 13590*(w110N/5000)
private theorem w110PrimeP : IsPrimeNat w110P :=
  oma_proth w110P 10139 421 10825 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem w110PrimeQ : IsPrimeNat w110Q :=
  oma_proth w110Q 10139 7 10825 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w110Window : intervalExcluded (w110N+1) w110U :=
  oma_adjacent_window_tight w110P w110Q w110N w110U 4810 4813
    w110PrimeP.1 w110PrimeQ.1 w110PrimeP.2 w110PrimeQ.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w110Complete : intervalExcluded 2 w110U :=
  intervalExcluded_join _ _ _ _ omaCompleteMaxTight w110Window (by decide +kernel)
theorem gap_at_least_three_w110 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w110U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w110Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w110Window
#print axioms gap_at_least_three_w110
end Erdos287
