module
public import RowRequestBridge
public import Rosa55Primes
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_row_0 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 9791*c∈xs) : False := by
  apply forbidden_row_request 9791 720720 xs (List.range' 6 11) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime9791.2
  · apply bounded_row_sublist 9791 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-6,by omega,by omega⟩

theorem rosa_row_1 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 14741*c∈xs) : False := by
  apply forbidden_row_request 14741 2520 xs (List.range' 4 7) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime14741.2
  · apply bounded_row_sublist 14741 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_2 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 19717*c∈xs) : False := by
  apply forbidden_row_request 19717 840 xs (List.range' 3 6) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime19717.2
  · apply bounded_row_sublist 19717 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_3 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 19739*c∈xs) : False := by
  apply forbidden_row_request 19739 840 xs (List.range' 3 6) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime19739.2
  · apply bounded_row_sublist 19739 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_4 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 59243*c∈xs) : False := by
  apply forbidden_row_request 59243 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime59243.2
  · apply bounded_row_sublist 59243 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_5 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 59627*c∈xs) : False := by
  apply forbidden_row_request 59627 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime59627.2
  · apply bounded_row_sublist 59627 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_6 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 30203*c∈xs) : False := by
  apply forbidden_row_request 30203 60 xs (List.range' 2 4) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime30203.2
  · apply bounded_row_sublist 30203 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_7 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 20333*c∈xs) : False := by
  apply forbidden_row_request 20333 420 xs (List.range' 3 5) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime20333.2
  · apply bounded_row_sublist 20333 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_8 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 31147*c∈xs) : False := by
  apply forbidden_row_request 31147 60 xs (List.range' 2 4) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime31147.2
  · apply bounded_row_sublist 31147 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_9 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 31193*c∈xs) : False := by
  apply forbidden_row_request 31193 60 xs (List.range' 2 4) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime31193.2
  · apply bounded_row_sublist 31193 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_10 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 20897*c∈xs) : False := by
  apply forbidden_row_request 20897 420 xs (List.range' 3 5) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime20897.2
  · apply bounded_row_sublist 20897 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_11 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 12547*c∈xs) : False := by
  apply forbidden_row_request 12547 27720 xs (List.range' 5 8) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime12547.2
  · apply bounded_row_sublist 12547 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_12 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 62897*c∈xs) : False := by
  apply forbidden_row_request 62897 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime62897.2
  · apply bounded_row_sublist 62897 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_13 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 63521*c∈xs) : False := by
  apply forbidden_row_request 63521 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime63521.2
  · apply bounded_row_sublist 63521 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_14 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 63853*c∈xs) : False := by
  apply forbidden_row_request 63853 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime63853.2
  · apply bounded_row_sublist 63853 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_15 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 15971*c∈xs) : False := by
  apply forbidden_row_request 15971 2520 xs (List.range' 4 6) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime15971.2
  · apply bounded_row_sublist 15971 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_16 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 64693*c∈xs) : False := by
  apply forbidden_row_request 64693 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime64693.2
  · apply bounded_row_sublist 64693 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_17 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 64811*c∈xs) : False := by
  apply forbidden_row_request 64811 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime64811.2
  · apply bounded_row_sublist 64811 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_18 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 13241*c∈xs) : False := by
  apply forbidden_row_request 13241 27720 xs (List.range' 5 7) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13241.2
  · apply bounded_row_sublist 13241 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_19 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 9461*c∈xs) : False := by
  apply forbidden_row_request 9461 720720 xs (List.range' 7 10) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime9461.2
  · apply bounded_row_sublist 9461 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-7,by omega,by omega⟩

theorem rosa_row_20 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 66449*c∈xs) : False := by
  apply forbidden_row_request 66449 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime66449.2
  · apply bounded_row_sublist 66449 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_21 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 13309*c∈xs) : False := by
  apply forbidden_row_request 13309 27720 xs (List.range' 5 7) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13309.2
  · apply bounded_row_sublist 13309 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_22 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 66617*c∈xs) : False := by
  apply forbidden_row_request 66617 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime66617.2
  · apply bounded_row_sublist 66617 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_23 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 16763*c∈xs) : False := by
  apply forbidden_row_request 16763 2520 xs (List.range' 4 6) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime16763.2
  · apply bounded_row_sublist 16763 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_24 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 33893*c∈xs) : False := by
  apply forbidden_row_request 33893 12 xs (List.range' 2 3) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime33893.2
  · apply bounded_row_sublist 33893 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_25 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 34313*c∈xs) : False := by
  apply forbidden_row_request 34313 12 xs (List.range' 2 3) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime34313.2
  · apply bounded_row_sublist 34313 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_26 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 11471*c∈xs) : False := by
  apply forbidden_row_request 11471 360360 xs (List.range' 5 9) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11471.2
  · apply bounded_row_sublist 11471 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_27 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 11497*c∈xs) : False := by
  apply forbidden_row_request 11497 360360 xs (List.range' 5 9) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11497.2
  · apply bounded_row_sublist 11497 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_28 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 23039*c∈xs) : False := by
  apply forbidden_row_request 23039 60 xs (List.range' 3 4) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime23039.2
  · apply bounded_row_sublist 23039 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_29 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 69259*c∈xs) : False := by
  apply forbidden_row_request 69259 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime69259.2
  · apply bounded_row_sublist 69259 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_30 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 34841*c∈xs) : False := by
  apply forbidden_row_request 34841 12 xs (List.range' 2 3) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime34841.2
  · apply bounded_row_sublist 34841 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_31 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 35159*c∈xs) : False := by
  apply forbidden_row_request 35159 12 xs (List.range' 2 3) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime35159.2
  · apply bounded_row_sublist 35159 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_32 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 70549*c∈xs) : False := by
  apply forbidden_row_request 70549 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime70549.2
  · apply bounded_row_sublist 70549 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_33 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 7963*c∈xs) : False := by
  apply forbidden_row_request 7963 232792560 xs (List.range' 8 12) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime7963.2
  · apply bounded_row_sublist 7963 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-8,by omega,by omega⟩

theorem rosa_row_34 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 23899*c∈xs) : False := by
  apply forbidden_row_request 23899 60 xs (List.range' 3 4) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime23899.2
  · apply bounded_row_sublist 23899 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_35 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 72053*c∈xs) : False := by
  apply forbidden_row_request 72053 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime72053.2
  · apply bounded_row_sublist 72053 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_36 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 18181*c∈xs) : False := by
  apply forbidden_row_request 18181 840 xs (List.range' 4 5) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18181.2
  · apply bounded_row_sublist 18181 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_37 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 72977*c∈xs) : False := by
  apply forbidden_row_request 72977 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime72977.2
  · apply bounded_row_sublist 72977 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_38 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 73907*c∈xs) : False := by
  apply forbidden_row_request 73907 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime73907.2
  · apply bounded_row_sublist 73907 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_39 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 73939*c∈xs) : False := by
  apply forbidden_row_request 73939 2 xs (List.range' 1 2) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime73939.2
  · apply bounded_row_sublist 73939 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

end Erdos287
