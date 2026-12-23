module
public import RowRequestBridge
public import Rosa55Primes
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_row_280 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,14,24,25,28,30], 4937*c∈xs) : False := by
  apply forbidden_row_request 4937 144403552893600 xs (List.range' 12 21) [12,14,24,25,28,30] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4937.2
  · apply bounded_row_sublist 4937 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_281 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13,16,18,20,21,28], 4967*c∈xs) : False := by
  apply forbidden_row_request 4967 72201776446800 xs (List.range' 12 20) [13,16,18,20,21,28] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4967.2
  · apply bounded_row_sublist 4967 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_282 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15,17,24,29,30,31], 4999*c∈xs) : False := by
  apply forbidden_row_request 4999 72201776446800 xs (List.range' 12 20) [15,17,24,29,30,31] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime4999.2
  · apply bounded_row_sublist 4999 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_283 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15,18,22,24,25,26,30], 5039*c∈xs) : False := by
  apply forbidden_row_request 5039 72201776446800 xs (List.range' 12 20) [15,18,22,24,25,26,30] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5039.2
  · apply bounded_row_sublist 5039 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_284 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,18,24,27,28,30,31], 5059*c∈xs) : False := by
  apply forbidden_row_request 5059 72201776446800 xs (List.range' 12 20) [12,18,24,27,28,30,31] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5059.2
  · apply bounded_row_sublist 5059 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_285 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,15,16,19,20,23], 5119*c∈xs) : False := by
  apply forbidden_row_request 5119 2329089562800 xs (List.range' 12 19) [14,15,16,19,20,23] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5119.2
  · apply bounded_row_sublist 5119 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_286 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,18,20,23,26,29], 5147*c∈xs) : False := by
  apply forbidden_row_request 5147 2329089562800 xs (List.range' 12 19) [12,18,20,23,26,29] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5147.2
  · apply bounded_row_sublist 5147 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-12,by omega,by omega⟩

theorem rosa_row_287 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13,14,17,18,21,23], 5279*c∈xs) : False := by
  apply forbidden_row_request 5279 2329089562800 xs (List.range' 11 19) [13,14,17,18,21,23] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5279.2
  · apply bounded_row_sublist 5279 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_288 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,18,21,22,23,27], 5381*c∈xs) : False := by
  apply forbidden_row_request 5381 2329089562800 xs (List.range' 11 19) [12,18,21,22,23,27] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5381.2
  · apply bounded_row_sublist 5381 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_289 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11,14,15,18,20], 5399*c∈xs) : False := by
  apply forbidden_row_request 5399 2329089562800 xs (List.range' 11 19) [11,14,15,18,20] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5399.2
  · apply bounded_row_sublist 5399 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_290 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,20,26,27,28], 5483*c∈xs) : False := by
  apply forbidden_row_request 5483 80313433200 xs (List.range' 11 18) [12,20,26,27,28] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5483.2
  · apply bounded_row_sublist 5483 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_291 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11,12,14,22,23], 5519*c∈xs) : False := by
  apply forbidden_row_request 5519 80313433200 xs (List.range' 11 18) [11,12,14,22,23] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5519.2
  · apply bounded_row_sublist 5519 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_292 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,21,22,25], 5563*c∈xs) : False := by
  apply forbidden_row_request 5563 80313433200 xs (List.range' 11 18) [14,21,22,25] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5563.2
  · apply bounded_row_sublist 5563 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_293 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,25,26,28], 5569*c∈xs) : False := by
  apply forbidden_row_request 5569 80313433200 xs (List.range' 11 18) [12,25,26,28] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5569.2
  · apply bounded_row_sublist 5569 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_294 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16,19,22], 5669*c∈xs) : False := by
  apply forbidden_row_request 5669 80313433200 xs (List.range' 11 17) [16,19,22] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5669.2
  · apply bounded_row_sublist 5669 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_295 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,19,21,23,24], 5683*c∈xs) : False := by
  apply forbidden_row_request 5683 80313433200 xs (List.range' 11 17) [14,19,21,23,24] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5683.2
  · apply bounded_row_sublist 5683 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-11,by omega,by omega⟩

theorem rosa_row_296 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,15,17,18,22], 5741*c∈xs) : False := by
  apply forbidden_row_request 5741 80313433200 xs (List.range' 10 18) [12,15,17,18,22] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5741.2
  · apply bounded_row_sublist 5741 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_297 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13,19,21,24,27], 5801*c∈xs) : False := by
  apply forbidden_row_request 5801 80313433200 xs (List.range' 10 18) [13,19,21,24,27] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5801.2
  · apply bounded_row_sublist 5801 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_298 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,16,17,21], 5879*c∈xs) : False := by
  apply forbidden_row_request 5879 26771144400 xs (List.range' 10 17) [12,16,17,21] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5879.2
  · apply bounded_row_sublist 5879 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_299 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10,15,18,21], 5939*c∈xs) : False := by
  apply forbidden_row_request 5939 26771144400 xs (List.range' 10 17) [10,15,18,21] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime5939.2
  · apply bounded_row_sublist 5939 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_300 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10,15,16,21,26], 6047*c∈xs) : False := by
  apply forbidden_row_request 6047 26771144400 xs (List.range' 10 17) [10,15,16,21,26] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6047.2
  · apply bounded_row_sublist 6047 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_301 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[15,18,20], 6091*c∈xs) : False := by
  apply forbidden_row_request 6091 26771144400 xs (List.range' 10 16) [15,18,20] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6091.2
  · apply bounded_row_sublist 6091 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_302 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16,25], 6121*c∈xs) : False := by
  apply forbidden_row_request 6121 26771144400 xs (List.range' 10 16) [16,25] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6121.2
  · apply bounded_row_sublist 6121 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_303 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,19,25], 6133*c∈xs) : False := by
  apply forbidden_row_request 6133 26771144400 xs (List.range' 10 16) [14,19,25] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6133.2
  · apply bounded_row_sublist 6133 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_304 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14,15,17], 6151*c∈xs) : False := by
  apply forbidden_row_request 6151 26771144400 xs (List.range' 10 16) [14,15,17] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6151.2
  · apply bounded_row_sublist 6151 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_305 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,18,20], 6173*c∈xs) : False := by
  apply forbidden_row_request 6173 26771144400 xs (List.range' 10 16) [12,18,20] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6173.2
  · apply bounded_row_sublist 6173 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_306 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,24,25], 6211*c∈xs) : False := by
  apply forbidden_row_request 6211 26771144400 xs (List.range' 10 16) [12,24,25] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6211.2
  · apply bounded_row_sublist 6211 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_307 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11,13,24], 6257*c∈xs) : False := by
  apply forbidden_row_request 6257 26771144400 xs (List.range' 10 16) [11,13,24] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6257.2
  · apply bounded_row_sublist 6257 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_308 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11,12,16,21], 6263*c∈xs) : False := by
  apply forbidden_row_request 6263 26771144400 xs (List.range' 10 16) [11,12,16,21] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6263.2
  · apply bounded_row_sublist 6263 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_309 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10,17,20,25], 6269*c∈xs) : False := by
  apply forbidden_row_request 6269 26771144400 xs (List.range' 10 16) [10,17,20,25] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6269.2
  · apply bounded_row_sublist 6269 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_310 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11,12,15,18], 6271*c∈xs) : False := by
  apply forbidden_row_request 6271 26771144400 xs (List.range' 10 16) [11,12,15,18] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6271.2
  · apply bounded_row_sublist 6271 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_311 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16,22], 6299*c∈xs) : False := by
  apply forbidden_row_request 6299 26771144400 xs (List.range' 10 16) [16,22] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6299.2
  · apply bounded_row_sublist 6299 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-10,by omega,by omega⟩

theorem rosa_row_312 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10,18,19,20,21], 6481*c∈xs) : False := by
  apply forbidden_row_request 6481 5354228880 xs (List.range' 9 16) [10,18,19,20,21] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6481.2
  · apply bounded_row_sublist 6481 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-9,by omega,by omega⟩

theorem rosa_row_313 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12,15,23], 6529*c∈xs) : False := by
  apply forbidden_row_request 6529 5354228880 xs (List.range' 9 16) [12,15,23] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6529.2
  · apply bounded_row_sublist 6529 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-9,by omega,by omega⟩

theorem rosa_row_314 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[19,21], 6599*c∈xs) : False := by
  apply forbidden_row_request 6599 5354228880 xs (List.range' 9 15) [19,21] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6599.2
  · apply bounded_row_sublist 6599 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-9,by omega,by omega⟩

theorem rosa_row_315 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9,15,17], 6719*c∈xs) : False := by
  apply forbidden_row_request 6719 5354228880 xs (List.range' 9 15) [9,15,17] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6719.2
  · apply bounded_row_sublist 6719 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-9,by omega,by omega⟩

theorem rosa_row_316 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11,18,22], 6841*c∈xs) : False := by
  apply forbidden_row_request 6841 5354228880 xs (List.range' 9 15) [11,18,22] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6841.2
  · apply bounded_row_sublist 6841 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-9,by omega,by omega⟩

theorem rosa_row_317 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[18,20], 6857*c∈xs) : False := by
  apply forbidden_row_request 6857 5354228880 xs (List.range' 9 15) [18,20] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime6857.2
  · apply bounded_row_sublist 6857 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-9,by omega,by omega⟩

end Erdos287
