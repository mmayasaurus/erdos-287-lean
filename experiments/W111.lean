module
public import W110
public import OMAProth
public import OMAExtendedInterval
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w111P : Nat := 88106717595899149340335757759746231792942403856183981877986379139186555283950679521878386309963355279871219715758064333091557536162616692876499124997445454786632254524556262151468543573481730344543860011300*2^10140+1
def w111Q : Nat := 88070113226312153432840811454071222972089498827577341254023775741122913175398975874382799111662581139746636741218904356218648704614564089348091771808829980979076528619062055146004701220522244789768395175400*2^10140+1
def w111N : Nat := 2406*w111P
def w111U : Nat := 13590*(w111N/5000)
private theorem w111PrimeP : IsPrimeNat w111P :=
  oma_proth w111P 10139 7 10825 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem w111PrimeQ : IsPrimeNat w111Q :=
  oma_proth w111Q 10139 7 10825 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w111Window : intervalExcluded (w111N+1) w111U :=
  oma_adjacent_window_tight w111P w111Q w111N w111U 6539 6542
    w111PrimeP.1 w111PrimeQ.1 w111PrimeP.2 w111PrimeQ.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w111Complete : intervalExcluded 2 w111U :=
  intervalExcluded_join _ _ _ _ w110Complete w111Window (by decide +kernel)
theorem gap_at_least_three_w111 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w111U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w111Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w111Window
#print axioms gap_at_least_three_w111
end Erdos287
