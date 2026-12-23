module
public import W111
public import OMAProth
public import OMAExtendedInterval
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w112P : Nat := 88070113226312153432840811454071222972089498827577341254023775741122913175398975874382799111662581139746636741218904356218648704614564089348091771808829980979076528619062055146004701220522244789768395175400*2^10140+1
def w112Q : Nat := 88036854120108863344686415377238114504199736932249706306420292442127020836586514025487639444324339983727094959972220479951194532143032909556041888209204289898646363766864524158411799143022047567415763606225*2^10140+1
def w112N : Nat := 2647*w112P
def w112U : Nat := 13590*(w112N/5000)
private theorem w112PrimeP : IsPrimeNat w112P :=
  oma_proth w112P 10139 7 10825 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem w112PrimeQ : IsPrimeNat w112Q :=
  oma_proth w112Q 10139 7 10825 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w112Window : intervalExcluded (w112N+1) w112U :=
  oma_adjacent_window_tight w112P w112Q w112N w112U 7194 7197
    w112PrimeP.1 w112PrimeQ.1 w112PrimeP.2 w112PrimeQ.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w112Complete : intervalExcluded 2 w112U :=
  intervalExcluded_join _ _ _ _ w111Complete w112Window (by decide +kernel)
theorem gap_at_least_three_w112 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w112U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w112Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w112Window
#print axioms gap_at_least_three_w112
end Erdos287
