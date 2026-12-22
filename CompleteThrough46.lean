module

public import RecoveryNextFinal
public import SafeBridge
public import SquareAfterSafeBridge
public import RefinedVerified
public import DirectJoin
public import FifthJoin
public import NinthJoin
public import ThirteenthJoin
public import FifteenthJoin
public import NineteenthJoin
public import FortysixthJoin
public import FortysecondJoin
public import FortiethJoin
public import ThirtyseventhJoin
public import ThirtythirdJoin
public import TwentyninthJoin
public import TwentysixthJoin
public import TwentyfourthJoin

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem completeThrough46 : intervalExcluded 2 fortysixthU := by
  have h1 := safeJoin verifiedThroughRecoveryNext
  have h2 := afterSafeJoin h1
  have h3 := refinedContinuous h2
  have h4 := directJoin h3
  have h5 := fifthJoin h4
  have h6 := ninthJoin h5
  have h7 := thirteenthJoin h6
  have h8 := fifteenthJoin h7
  have h9 := nineteenthJoin h8
  exact fortysixthJoin (fortysecondJoin (fortiethJoin (thirtyseventhJoin (thirtythirdJoin (twentyninthJoin (twentysixthJoin (twentyfourthJoin h9)))))))

theorem gap_at_least_three_through_46 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ fortysixthU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact completeThrough46 xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_46
end Erdos287
