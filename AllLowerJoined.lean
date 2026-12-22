module

public import EarlyWideJoined
public import MidReplay1897
public import PrefixToSeven

@[expose] public section


namespace Erdos287

/-- The verified public lower chain and the locally verified higher windows. -/
theorem lowerJoinedThroughSeven : intervalExcluded 2 SevenWindowsEnd := by
  have mid : intervalExcluded midLower SevenWindowsEnd :=
    intervalExcluded_join _ 25261935071862419466869792573005013897053010739636668595627920753081467005000723463163184744716234698077559679718422033373476290320659043951171058630432636279823141416671218821712906263399643237231357359791241303878400656434872572270341742549539222241544532539227870104040051723459711728844330674154809095642146084173746490437396445057409692959066881849157526800376821483705250624474713016055122826029117994304183391901115151093903978113309151930602139658753145767365996364449397927166620992615877770368552905168232508653857436524171135748154591158189845685448122124333409857307008300790677782204535224463784336533382587557601470878724210142579651108161528962805867777634515529753438024347507292093474748728131993710282477972413793461537049626704679811483536056485049093777430962993641366282244814109315953583513583753222612787578355958079220514772530406073744558131452932092067910 _ _ midreplayChain1896 prefixToSeven
      (by decide +kernel)
  exact intervalExcluded_join _ earlyUpper _ _ verifiedBaseThroughWide339 mid earlyMiddleSeam

theorem no_unit_sum_at_or_below_seven (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ SevenWindowsEnd) (hlen : 2 ≤ xs.length)
    (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) : ¬smallGaps xs := by
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact lowerJoinedThroughSeven xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi

#print axioms no_unit_sum_at_or_below_seven
end Erdos287

namespace Erdos287

/-- A positive gap statement for strictly increasing lists, with adjacent witnesses. -/
theorem adjacent_large_gap_of_not_small (xs : List Nat) (ho : xs.Pairwise (· < ·))
    (hn : ¬smallGaps xs) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  induction xs with
  | nil => exact False.elim (hn trivial)
  | cons a t ih =>
    cases t with
    | nil => exact False.elim (hn trivial)
    | cons b rest =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp ho
      have hab := ha b (by simp)
      by_cases h : a + 3 ≤ b
      · exact ⟨[], rest, a, b, rfl, h⟩
      · have hs : ¬smallGaps (b :: rest) := fun hs => hn ⟨hab, by omega, hs⟩
        obtain ⟨p, s, x, y, hd, hg⟩ := ih ht hs
        exact ⟨a :: p, s, x, y, congrArg (List.cons a) hd, hg⟩

/-- Bounded Erdős #287: the gap is at least three. -/
theorem gap_at_least_three_through_seven (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ SevenWindowsEnd) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b :=
  adjacent_large_gap_of_not_small xs ho (no_unit_sum_at_or_below_seven xs M hm hhi hlen hpos he)

#print axioms gap_at_least_three_through_seven
end Erdos287
