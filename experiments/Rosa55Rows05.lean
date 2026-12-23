module
public import RowRequestBridge
public import Rosa55Primes
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_row_200 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 26731*c∈xs) : False := by
  apply forbidden_row_request 26731 60 xs (List.range' 3 3) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime26731.2
  · apply bounded_row_sublist 26731 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_201 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 14869*c∈xs) : False := by
  apply forbidden_row_request 14869 2520 xs (List.range' 4 7) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime14869.2
  · apply bounded_row_sublist 14869 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_202 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 44701*c∈xs) : False := by
  apply forbidden_row_request 44701 6 xs (List.range' 2 2) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime44701.2
  · apply bounded_row_sublist 44701 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_203 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 44809*c∈xs) : False := by
  apply forbidden_row_request 44809 6 xs (List.range' 2 2) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime44809.2
  · apply bounded_row_sublist 44809 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_204 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 22511*c∈xs) : False := by
  apply forbidden_row_request 22511 420 xs (List.range' 3 5) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime22511.2
  · apply bounded_row_sublist 22511 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_205 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 135571*c∈xs) : False := by
  apply forbidden_row_request 135571 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime135571.2
  · apply bounded_row_sublist 135571 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_206 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 136393*c∈xs) : False := by
  apply forbidden_row_request 136393 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime136393.2
  · apply bounded_row_sublist 136393 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_207 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16], 8537*c∈xs) : False := by
  apply forbidden_row_request 8537 12252240 xs (List.range' 7 12) [16] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime8537.2
  · apply bounded_row_sublist 8537 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-7,by omega,by omega⟩

theorem rosa_row_208 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12], 11399*c∈xs) : False := by
  apply forbidden_row_request 11399 360360 xs (List.range' 5 9) [12] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11399.2
  · apply bounded_row_sublist 11399 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_209 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[8], 17117*c∈xs) : False := by
  apply forbidden_row_request 17117 2520 xs (List.range' 4 6) [8] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime17117.2
  · apply bounded_row_sublist 17117 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_210 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[16], 8599*c∈xs) : False := by
  apply forbidden_row_request 8599 12252240 xs (List.range' 7 12) [16] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime8599.2
  · apply bounded_row_sublist 8599 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-7,by omega,by omega⟩

theorem rosa_row_211 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 27647*c∈xs) : False := by
  apply forbidden_row_request 27647 60 xs (List.range' 3 3) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime27647.2
  · apply bounded_row_sublist 27647 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_212 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 15391*c∈xs) : False := by
  apply forbidden_row_request 15391 2520 xs (List.range' 4 7) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime15391.2
  · apply bounded_row_sublist 15391 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_213 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 138629*c∈xs) : False := by
  apply forbidden_row_request 138629 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime138629.2
  · apply bounded_row_sublist 138629 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_214 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 34807*c∈xs) : False := by
  apply forbidden_row_request 34807 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime34807.2
  · apply bounded_row_sublist 34807 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_215 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[10], 14009*c∈xs) : False := by
  apply forbidden_row_request 14009 27720 xs (List.range' 5 7) [10] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime14009.2
  · apply bounded_row_sublist 14009 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_216 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 28097*c∈xs) : False := by
  apply forbidden_row_request 28097 60 xs (List.range' 3 3) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime28097.2
  · apply bounded_row_sublist 28097 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_217 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 140639*c∈xs) : False := by
  apply forbidden_row_request 140639 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime140639.2
  · apply bounded_row_sublist 140639 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_218 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 141161*c∈xs) : False := by
  apply forbidden_row_request 141161 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime141161.2
  · apply bounded_row_sublist 141161 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_219 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 15739*c∈xs) : False := by
  apply forbidden_row_request 15739 2520 xs (List.range' 4 7) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime15739.2
  · apply bounded_row_sublist 15739 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_220 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 141871*c∈xs) : False := by
  apply forbidden_row_request 141871 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime141871.2
  · apply bounded_row_sublist 141871 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_221 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 70991*c∈xs) : False := by
  apply forbidden_row_request 70991 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime70991.2
  · apply bounded_row_sublist 70991 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_222 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 142559*c∈xs) : False := by
  apply forbidden_row_request 142559 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime142559.2
  · apply bounded_row_sublist 142559 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_223 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 144031*c∈xs) : False := by
  apply forbidden_row_request 144031 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime144031.2
  · apply bounded_row_sublist 144031 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_224 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 72091*c∈xs) : False := by
  apply forbidden_row_request 72091 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime72091.2
  · apply bounded_row_sublist 72091 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_225 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[11], 13163*c∈xs) : False := by
  apply forbidden_row_request 13163 27720 xs (List.range' 5 8) [11] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime13163.2
  · apply bounded_row_sublist 13163 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_226 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 28961*c∈xs) : False := by
  apply forbidden_row_request 28961 60 xs (List.range' 2 4) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime28961.2
  · apply bounded_row_sublist 28961 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_227 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 72643*c∈xs) : False := by
  apply forbidden_row_request 72643 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime72643.2
  · apply bounded_row_sublist 72643 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_228 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 16217*c∈xs) : False := by
  apply forbidden_row_request 16217 2520 xs (List.range' 4 6) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime16217.2
  · apply bounded_row_sublist 16217 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_229 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13], 11351*c∈xs) : False := by
  apply forbidden_row_request 11351 360360 xs (List.range' 6 8) [13] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11351.2
  · apply bounded_row_sublist 11351 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-6,by omega,by omega⟩

theorem rosa_row_230 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 148139*c∈xs) : False := by
  apply forbidden_row_request 148139 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime148139.2
  · apply bounded_row_sublist 148139 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_231 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12], 12409*c∈xs) : False := by
  apply forbidden_row_request 12409 27720 xs (List.range' 5 8) [12] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime12409.2
  · apply bounded_row_sublist 12409 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_232 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 24877*c∈xs) : False := by
  apply forbidden_row_request 24877 60 xs (List.range' 3 4) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime24877.2
  · apply bounded_row_sublist 24877 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_233 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 149969*c∈xs) : False := by
  apply forbidden_row_request 149969 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime149969.2
  · apply bounded_row_sublist 149969 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_234 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 150503*c∈xs) : False := by
  apply forbidden_row_request 150503 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime150503.2
  · apply bounded_row_sublist 150503 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_235 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 151169*c∈xs) : False := by
  apply forbidden_row_request 151169 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime151169.2
  · apply bounded_row_sublist 151169 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_236 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[8], 18947*c∈xs) : False := by
  apply forbidden_row_request 18947 840 xs (List.range' 4 5) [8] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18947.2
  · apply bounded_row_sublist 18947 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_237 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 151769*c∈xs) : False := by
  apply forbidden_row_request 151769 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime151769.2
  · apply bounded_row_sublist 151769 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_238 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[13], 11701*c∈xs) : False := by
  apply forbidden_row_request 11701 360360 xs (List.range' 5 9) [13] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime11701.2
  · apply bounded_row_sublist 11701 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-5,by omega,by omega⟩

theorem rosa_row_239 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[17], 8963*c∈xs) : False := by
  apply forbidden_row_request 8963 12252240 xs (List.range' 7 11) [17] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime8963.2
  · apply bounded_row_sublist 8963 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-7,by omega,by omega⟩

end Erdos287
