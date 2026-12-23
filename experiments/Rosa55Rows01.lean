module
public import RowRequestBridge
public import Rosa55Primes
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_row_40 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 74021*c∈xs) : False := by
  apply forbidden_row_request 74021 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime74021.2
  · apply bounded_row_sublist 74021 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_41 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 18517*c∈xs) : False := by
  apply forbidden_row_request 18517 840 xs (List.range' 4 5) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18517.2
  · apply bounded_row_sublist 18517 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_42 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 74077*c∈xs) : False := by
  apply forbidden_row_request 74077 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime74077.2
  · apply bounded_row_sublist 74077 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_43 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 74531*c∈xs) : False := by
  apply forbidden_row_request 74531 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime74531.2
  · apply bounded_row_sublist 74531 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_44 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 37493*c∈xs) : False := by
  apply forbidden_row_request 37493 12 xs (List.range' 2 3) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime37493.2
  · apply bounded_row_sublist 37493 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_45 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 12569*c∈xs) : False := by
  apply forbidden_row_request 12569 27720 xs (List.range' 5 8) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime12569.2
  · apply bounded_row_sublist 12569 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_46 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 25339*c∈xs) : False := by
  apply forbidden_row_request 25339 60 xs (List.range' 3 4) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime25339.2
  · apply bounded_row_sublist 25339 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_47 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 77267*c∈xs) : False := by
  apply forbidden_row_request 77267 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime77267.2
  · apply bounded_row_sublist 77267 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_48 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 78347*c∈xs) : False := by
  apply forbidden_row_request 78347 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime78347.2
  · apply bounded_row_sublist 78347 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_49 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 78427*c∈xs) : False := by
  apply forbidden_row_request 78427 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime78427.2
  · apply bounded_row_sublist 78427 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_50 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 13093*c∈xs) : False := by
  apply forbidden_row_request 13093 27720 xs (List.range' 5 8) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13093.2
  · apply bounded_row_sublist 13093 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_51 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 13151*c∈xs) : False := by
  apply forbidden_row_request 13151 27720 xs (List.range' 5 8) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13151.2
  · apply bounded_row_sublist 13151 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_52 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 11353*c∈xs) : False := by
  apply forbidden_row_request 11353 360360 xs (List.range' 6 8) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11353.2
  · apply bounded_row_sublist 11353 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-6,by omega,by omega⟩

theorem rosa_row_53 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 79561*c∈xs) : False := by
  apply forbidden_row_request 79561 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime79561.2
  · apply bounded_row_sublist 79561 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_54 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 79579*c∈xs) : False := by
  apply forbidden_row_request 79579 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime79579.2
  · apply bounded_row_sublist 79579 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_55 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 11437*c∈xs) : False := by
  apply forbidden_row_request 11437 360360 xs (List.range' 5 9) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11437.2
  · apply bounded_row_sublist 11437 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_56 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 13399*c∈xs) : False := by
  apply forbidden_row_request 13399 27720 xs (List.range' 5 7) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13399.2
  · apply bounded_row_sublist 13399 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_57 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 80657*c∈xs) : False := by
  apply forbidden_row_request 80657 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime80657.2
  · apply bounded_row_sublist 80657 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_58 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 13487*c∈xs) : False := by
  apply forbidden_row_request 13487 27720 xs (List.range' 5 7) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13487.2
  · apply bounded_row_sublist 13487 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_59 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 40493*c∈xs) : False := by
  apply forbidden_row_request 40493 6 xs (List.range' 2 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime40493.2
  · apply bounded_row_sublist 40493 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_60 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 40583*c∈xs) : False := by
  apply forbidden_row_request 40583 6 xs (List.range' 2 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime40583.2
  · apply bounded_row_sublist 40583 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_61 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 16267*c∈xs) : False := by
  apply forbidden_row_request 16267 2520 xs (List.range' 4 6) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime16267.2
  · apply bounded_row_sublist 16267 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_62 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 13597*c∈xs) : False := by
  apply forbidden_row_request 13597 27720 xs (List.range' 5 7) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13597.2
  · apply bounded_row_sublist 13597 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_63 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 16381*c∈xs) : False := by
  apply forbidden_row_request 16381 2520 xs (List.range' 4 6) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime16381.2
  · apply bounded_row_sublist 16381 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_64 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 9109*c∈xs) : False := by
  apply forbidden_row_request 9109 12252240 xs (List.range' 7 11) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime9109.2
  · apply bounded_row_sublist 9109 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-7,by omega,by omega⟩

theorem rosa_row_65 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 83059*c∈xs) : False := by
  apply forbidden_row_request 83059 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime83059.2
  · apply bounded_row_sublist 83059 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_66 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 41999*c∈xs) : False := by
  apply forbidden_row_request 41999 6 xs (List.range' 2 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime41999.2
  · apply bounded_row_sublist 41999 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_67 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 42283*c∈xs) : False := by
  apply forbidden_row_request 42283 6 xs (List.range' 2 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime42283.2
  · apply bounded_row_sublist 42283 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_68 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 84697*c∈xs) : False := by
  apply forbidden_row_request 84697 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime84697.2
  · apply bounded_row_sublist 84697 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_69 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 42491*c∈xs) : False := by
  apply forbidden_row_request 42491 6 xs (List.range' 2 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime42491.2
  · apply bounded_row_sublist 42491 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_70 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 28393*c∈xs) : False := by
  apply forbidden_row_request 28393 60 xs (List.range' 3 3) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime28393.2
  · apply bounded_row_sublist 28393 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_71 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 85517*c∈xs) : False := by
  apply forbidden_row_request 85517 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime85517.2
  · apply bounded_row_sublist 85517 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_72 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 86381*c∈xs) : False := by
  apply forbidden_row_request 86381 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime86381.2
  · apply bounded_row_sublist 86381 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_73 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 21803*c∈xs) : False := by
  apply forbidden_row_request 21803 420 xs (List.range' 3 5) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime21803.2
  · apply bounded_row_sublist 21803 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_74 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 14633*c∈xs) : False := by
  apply forbidden_row_request 14633 2520 xs (List.range' 4 7) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime14633.2
  · apply bounded_row_sublist 14633 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_75 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 29473*c∈xs) : False := by
  apply forbidden_row_request 29473 60 xs (List.range' 2 4) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime29473.2
  · apply bounded_row_sublist 29473 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_76 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 29531*c∈xs) : False := by
  apply forbidden_row_request 29531 60 xs (List.range' 2 4) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime29531.2
  · apply bounded_row_sublist 29531 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_77 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 88729*c∈xs) : False := by
  apply forbidden_row_request 88729 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime88729.2
  · apply bounded_row_sublist 88729 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_78 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 12689*c∈xs) : False := by
  apply forbidden_row_request 12689 27720 xs (List.range' 5 8) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime12689.2
  · apply bounded_row_sublist 12689 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_79 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 22271*c∈xs) : False := by
  apply forbidden_row_request 22271 420 xs (List.range' 3 5) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime22271.2
  · apply bounded_row_sublist 22271 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

end Erdos287
