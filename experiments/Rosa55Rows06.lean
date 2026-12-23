module
public import RowRequestBridge
public import Rosa55Primes
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_row_240 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 38327*c∈xs) : False := by
  apply forbidden_row_request 38327 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime38327.2
  · apply bounded_row_sublist 38327 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_241 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 153523*c∈xs) : False := by
  apply forbidden_row_request 153523 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime153523.2
  · apply bounded_row_sublist 153523 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_242 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13], 11813*c∈xs) : False := by
  apply forbidden_row_request 11813 360360 xs (List.range' 5 9) [13] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11813.2
  · apply bounded_row_sublist 11813 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_243 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15], 10243*c∈xs) : False := by
  apply forbidden_row_request 10243 360360 xs (List.range' 6 10) [15] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime10243.2
  · apply bounded_row_sublist 10243 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-6,by omega,by omega⟩

theorem rosa_row_244 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 76831*c∈xs) : False := by
  apply forbidden_row_request 76831 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime76831.2
  · apply bounded_row_sublist 76831 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_245 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 154591*c∈xs) : False := by
  apply forbidden_row_request 154591 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime154591.2
  · apply bounded_row_sublist 154591 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_246 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10], 15497*c∈xs) : False := by
  apply forbidden_row_request 15497 2520 xs (List.range' 4 7) [10] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime15497.2
  · apply bounded_row_sublist 15497 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_247 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 155443*c∈xs) : False := by
  apply forbidden_row_request 155443 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime155443.2
  · apply bounded_row_sublist 155443 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_248 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14], 11131*c∈xs) : False := by
  apply forbidden_row_request 11131 360360 xs (List.range' 6 9) [14] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11131.2
  · apply bounded_row_sublist 11131 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-6,by omega,by omega⟩

theorem rosa_row_249 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 51977*c∈xs) : False := by
  apply forbidden_row_request 51977 6 xs (List.range' 2 2) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime51977.2
  · apply bounded_row_sublist 51977 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_250 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[8], 19507*c∈xs) : False := by
  apply forbidden_row_request 19507 840 xs (List.range' 3 6) [8] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime19507.2
  · apply bounded_row_sublist 19507 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_251 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 78059*c∈xs) : False := by
  apply forbidden_row_request 78059 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime78059.2
  · apply bounded_row_sublist 78059 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_252 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 39157*c∈xs) : False := by
  apply forbidden_row_request 39157 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime39157.2
  · apply bounded_row_sublist 39157 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_253 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 39181*c∈xs) : False := by
  apply forbidden_row_request 39181 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime39181.2
  · apply bounded_row_sublist 39181 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_254 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10], 15683*c∈xs) : False := by
  apply forbidden_row_request 15683 2520 xs (List.range' 4 7) [10] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime15683.2
  · apply bounded_row_sublist 15683 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_255 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11], 14293*c∈xs) : False := by
  apply forbidden_row_request 14293 27720 xs (List.range' 4 8) [11] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime14293.2
  · apply bounded_row_sublist 14293 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_256 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 17471*c∈xs) : False := by
  apply forbidden_row_request 17471 2520 xs (List.range' 4 6) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime17471.2
  · apply bounded_row_sublist 17471 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_257 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 78791*c∈xs) : False := by
  apply forbidden_row_request 78791 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime78791.2
  · apply bounded_row_sublist 78791 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_258 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 157813*c∈xs) : False := by
  apply forbidden_row_request 157813 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime157813.2
  · apply bounded_row_sublist 157813 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_259 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[19,20,21,26,27,29,33,35,36,40,41,42,43,44,45], 3463*c∈xs) : False := by
  apply forbidden_row_request 3463 9419588158802421600 xs (List.range' 17 29) [19,20,21,26,27,29,33,35,36,40,41,42,43,44,45] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime3463.2
  · apply bounded_row_sublist 3463 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-17,by omega,by omega⟩

theorem rosa_row_260 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[18,19,22,23,24,26,28,31,35,36,37,38,40,44], 3529*c∈xs) : False := by
  apply forbidden_row_request 3529 9419588158802421600 xs (List.range' 17 28) [18,19,22,23,24,26,28,31,35,36,37,38,40,44] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime3529.2
  · apply bounded_row_sublist 3529 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-17,by omega,by omega⟩

theorem rosa_row_261 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16,18,20,21,22,24,30,33,36,37,38,39,41,42], 3697*c∈xs) : False := by
  apply forbidden_row_request 3697 219060189739591200 xs (List.range' 16 27) [16,18,20,21,22,24,30,33,36,37,38,39,41,42] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime3697.2
  · apply bounded_row_sublist 3697 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-16,by omega,by omega⟩

theorem rosa_row_262 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16,18,19,20,23,24,30,32,35,36,37,38,40,42], 3701*c∈xs) : False := by
  apply forbidden_row_request 3701 219060189739591200 xs (List.range' 16 27) [16,18,19,20,23,24,30,32,35,36,37,38,40,42] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime3701.2
  · apply bounded_row_sublist 3701 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-16,by omega,by omega⟩

theorem rosa_row_263 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15,16,17,24,26,27,28,29,34,35,37,39,40], 3931*c∈xs) : False := by
  apply forbidden_row_request 3931 5342931457063200 xs (List.range' 15 26) [15,16,17,24,26,27,28,29,34,35,37,39,40] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime3931.2
  · apply bounded_row_sublist 3931 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-15,by omega,by omega⟩

theorem rosa_row_264 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[18,20,23,26,29,30,31,34,37,38,39], 4003*c∈xs) : False := by
  apply forbidden_row_request 4003 5342931457063200 xs (List.range' 15 25) [18,20,23,26,29,30,31,34,37,38,39] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4003.2
  · apply bounded_row_sublist 4003 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-15,by omega,by omega⟩

theorem rosa_row_265 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15,21,22,24,25,26,27,28,33,36,38], 4027*c∈xs) : False := by
  apply forbidden_row_request 4027 5342931457063200 xs (List.range' 15 25) [15,21,22,24,25,26,27,28,33,36,38] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4027.2
  · apply bounded_row_sublist 4027 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-15,by omega,by omega⟩

theorem rosa_row_266 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[17,19,20,22,26,27,28,29,30,31,36], 4099*c∈xs) : False := by
  apply forbidden_row_request 4099 5342931457063200 xs (List.range' 14 25) [17,19,20,22,26,27,28,29,30,31,36] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4099.2
  · apply bounded_row_sublist 4099 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-14,by omega,by omega⟩

theorem rosa_row_267 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15,16,19,20,21,22,26,27,29,37,38], 4153*c∈xs) : False := by
  apply forbidden_row_request 4153 5342931457063200 xs (List.range' 14 25) [15,16,19,20,21,22,26,27,29,37,38] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4153.2
  · apply bounded_row_sublist 4153 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-14,by omega,by omega⟩

theorem rosa_row_268 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,15,19,20,27,29,30,34,35,36,37], 4259*c∈xs) : False := by
  apply forbidden_row_request 4259 5342931457063200 xs (List.range' 14 24) [14,15,19,20,27,29,30,34,35,36,37] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4259.2
  · apply bounded_row_sublist 4259 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-14,by omega,by omega⟩

theorem rosa_row_269 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,17,18,21,24,28,29,30,31,34], 4357*c∈xs) : False := by
  apply forbidden_row_request 4357 144403552893600 xs (List.range' 14 23) [14,17,18,21,24,28,29,30,31,34] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4357.2
  · apply bounded_row_sublist 4357 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-14,by omega,by omega⟩

theorem rosa_row_270 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[17,18,19,20,22,24,25,26,28,30], 4421*c∈xs) : False := by
  apply forbidden_row_request 4421 144403552893600 xs (List.range' 13 23) [17,18,19,20,22,24,25,26,28,30] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4421.2
  · apply bounded_row_sublist 4421 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-13,by omega,by omega⟩

theorem rosa_row_271 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,15,16,18,21,22,25,26,27,33], 4481*c∈xs) : False := by
  apply forbidden_row_request 4481 144403552893600 xs (List.range' 13 23) [14,15,16,18,21,22,25,26,27,33] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4481.2
  · apply bounded_row_sublist 4481 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-13,by omega,by omega⟩

theorem rosa_row_272 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13,15,18,19,20,27,30,31,34], 4519*c∈xs) : False := by
  apply forbidden_row_request 4519 144403552893600 xs (List.range' 13 22) [13,15,18,19,20,27,30,31,34] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4519.2
  · apply bounded_row_sublist 4519 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-13,by omega,by omega⟩

theorem rosa_row_273 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,16,20,22,24,25,28,32], 4561*c∈xs) : False := by
  apply forbidden_row_request 4561 144403552893600 xs (List.range' 13 22) [14,16,20,22,24,25,28,32] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4561.2
  · apply bounded_row_sublist 4561 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-13,by omega,by omega⟩

theorem rosa_row_274 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,17,19,22,23,26,30,32], 4621*c∈xs) : False := by
  apply forbidden_row_request 4621 144403552893600 xs (List.range' 13 22) [14,17,19,22,23,26,30,32] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4621.2
  · apply bounded_row_sublist 4621 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-13,by omega,by omega⟩

theorem rosa_row_275 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,17,18,25,29,30,33], 4729*c∈xs) : False := by
  apply forbidden_row_request 4729 144403552893600 xs (List.range' 13 21) [14,17,18,25,29,30,33] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4729.2
  · apply bounded_row_sublist 4729 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-13,by omega,by omega⟩

theorem rosa_row_276 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13,16,18,19,24,25,26,27], 4751*c∈xs) : False := by
  apply forbidden_row_request 4751 144403552893600 xs (List.range' 12 22) [13,16,18,19,24,25,26,27] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4751.2
  · apply bounded_row_sublist 4751 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_277 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13,16,17,18,22,25,32], 4799*c∈xs) : False := by
  apply forbidden_row_request 4799 144403552893600 xs (List.range' 12 21) [13,16,17,18,22,25,32] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4799.2
  · apply bounded_row_sublist 4799 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_278 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,19,24,26,28,29,30], 4801*c∈xs) : False := by
  apply forbidden_row_request 4801 144403552893600 xs (List.range' 12 21) [14,19,24,26,28,29,30] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4801.2
  · apply bounded_row_sublist 4801 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_279 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[19,22,23,24,27,32], 4831*c∈xs) : False := by
  apply forbidden_row_request 4831 144403552893600 xs (List.range' 12 21) [19,22,23,24,27,32] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4831.2
  · apply bounded_row_sublist 4831 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

end Erdos287
