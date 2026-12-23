module
public import RowRequestBridge
public import Rosa55Primes
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_row_160 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 59671*c∈xs) : False := by
  apply forbidden_row_request 59671 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime59671.2
  · apply bounded_row_sublist 59671 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_161 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 120091*c∈xs) : False := by
  apply forbidden_row_request 120091 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime120091.2
  · apply bounded_row_sublist 120091 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_162 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 24029*c∈xs) : False := by
  apply forbidden_row_request 24029 60 xs (List.range' 3 4) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime24029.2
  · apply bounded_row_sublist 24029 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_163 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 30109*c∈xs) : False := by
  apply forbidden_row_request 30109 60 xs (List.range' 2 4) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime30109.2
  · apply bounded_row_sublist 30109 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_164 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 120937*c∈xs) : False := by
  apply forbidden_row_request 120937 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime120937.2
  · apply bounded_row_sublist 120937 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_165 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 60493*c∈xs) : False := by
  apply forbidden_row_request 60493 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime60493.2
  · apply bounded_row_sublist 60493 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_166 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 20201*c∈xs) : False := by
  apply forbidden_row_request 20201 420 xs (List.range' 3 5) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime20201.2
  · apply bounded_row_sublist 20201 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_167 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 121997*c∈xs) : False := by
  apply forbidden_row_request 121997 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime121997.2
  · apply bounded_row_sublist 121997 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_168 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 61001*c∈xs) : False := by
  apply forbidden_row_request 61001 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime61001.2
  · apply bounded_row_sublist 61001 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_169 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 61007*c∈xs) : False := by
  apply forbidden_row_request 61007 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime61007.2
  · apply bounded_row_sublist 61007 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_170 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 122387*c∈xs) : False := by
  apply forbidden_row_request 122387 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime122387.2
  · apply bounded_row_sublist 122387 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_171 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 122971*c∈xs) : False := by
  apply forbidden_row_request 122971 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime122971.2
  · apply bounded_row_sublist 122971 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_172 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[8], 15439*c∈xs) : False := by
  apply forbidden_row_request 15439 2520 xs (List.range' 4 7) [8] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime15439.2
  · apply bounded_row_sublist 15439 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_173 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 61757*c∈xs) : False := by
  apply forbidden_row_request 61757 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime61757.2
  · apply bounded_row_sublist 61757 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_174 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 123527*c∈xs) : False := by
  apply forbidden_row_request 123527 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime123527.2
  · apply bounded_row_sublist 123527 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_175 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 20627*c∈xs) : False := by
  apply forbidden_row_request 20627 420 xs (List.range' 3 5) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime20627.2
  · apply bounded_row_sublist 20627 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_176 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 123787*c∈xs) : False := by
  apply forbidden_row_request 123787 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime123787.2
  · apply bounded_row_sublist 123787 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_177 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 62047*c∈xs) : False := by
  apply forbidden_row_request 62047 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime62047.2
  · apply bounded_row_sublist 62047 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_178 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[1], 124669*c∈xs) : False := by
  apply forbidden_row_request 124669 1 xs (List.range' 1 1) [1] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime124669.2
  · apply bounded_row_sublist 124669 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_179 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 41609*c∈xs) : False := by
  apply forbidden_row_request 41609 6 xs (List.range' 2 2) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime41609.2
  · apply bounded_row_sublist 41609 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_180 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 62987*c∈xs) : False := by
  apply forbidden_row_request 62987 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime62987.2
  · apply bounded_row_sublist 62987 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_181 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 18043*c∈xs) : False := by
  apply forbidden_row_request 18043 840 xs (List.range' 4 5) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18043.2
  · apply bounded_row_sublist 18043 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_182 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 21059*c∈xs) : False := by
  apply forbidden_row_request 21059 420 xs (List.range' 3 5) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime21059.2
  · apply bounded_row_sublist 21059 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_183 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[14], 9067*c∈xs) : False := by
  apply forbidden_row_request 9067 12252240 xs (List.range' 7 11) [14] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime9067.2
  · apply bounded_row_sublist 9067 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-7,by omega,by omega⟩

theorem rosa_row_184 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 63493*c∈xs) : False := by
  apply forbidden_row_request 63493 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime63493.2
  · apply bounded_row_sublist 63493 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_185 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 25409*c∈xs) : False := by
  apply forbidden_row_request 25409 60 xs (List.range' 3 4) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime25409.2
  · apply bounded_row_sublist 25409 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_186 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[12], 10589*c∈xs) : False := by
  apply forbidden_row_request 10589 360360 xs (List.range' 6 9) [12] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime10589.2
  · apply bounded_row_sublist 10589 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-6,by omega,by omega⟩

theorem rosa_row_187 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[3], 42569*c∈xs) : False := by
  apply forbidden_row_request 42569 6 xs (List.range' 2 2) [3] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime42569.2
  · apply bounded_row_sublist 42569 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_188 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 18253*c∈xs) : False := by
  apply forbidden_row_request 18253 840 xs (List.range' 4 5) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18253.2
  · apply bounded_row_sublist 18253 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_189 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 32069*c∈xs) : False := by
  apply forbidden_row_request 32069 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime32069.2
  · apply bounded_row_sublist 32069 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_190 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[6], 21589*c∈xs) : False := by
  apply forbidden_row_request 21589 420 xs (List.range' 3 5) [6] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime21589.2
  · apply bounded_row_sublist 21589 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_191 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 18517*c∈xs) : False := by
  apply forbidden_row_request 18517 840 xs (List.range' 4 5) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18517.2
  · apply bounded_row_sublist 18517 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_192 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 32609*c∈xs) : False := by
  apply forbidden_row_request 32609 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime32609.2
  · apply bounded_row_sublist 32609 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_193 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 65287*c∈xs) : False := by
  apply forbidden_row_request 65287 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime65287.2
  · apply bounded_row_sublist 65287 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_194 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[9], 14557*c∈xs) : False := by
  apply forbidden_row_request 14557 2520 xs (List.range' 4 7) [9] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime14557.2
  · apply bounded_row_sublist 14557 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_195 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[2], 65761*c∈xs) : False := by
  apply forbidden_row_request 65761 2 xs (List.range' 1 2) [2] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime65761.2
  · apply bounded_row_sublist 65761 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-1,by omega,by omega⟩

theorem rosa_row_196 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 18947*c∈xs) : False := by
  apply forbidden_row_request 18947 840 xs (List.range' 4 5) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime18947.2
  · apply bounded_row_sublist 18947 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-4,by omega,by omega⟩

theorem rosa_row_197 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[4], 33223*c∈xs) : False := by
  apply forbidden_row_request 33223 12 xs (List.range' 2 3) [4] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime33223.2
  · apply bounded_row_sublist 33223 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-2,by omega,by omega⟩

theorem rosa_row_198 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[7], 19013*c∈xs) : False := by
  apply forbidden_row_request 19013 840 xs (List.range' 3 6) [7] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime19013.2
  · apply bounded_row_sublist 19013 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

theorem rosa_row_199 (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hr : ∀ c∈[5], 26647*c∈xs) : False := by
  apply forbidden_row_request 26647 60 xs (List.range' 3 3) [5] (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)
  · exact rosaPrime26647.2
  · apply bounded_row_sublist 26647 56878 157995 xs _ (by decide) ho hb (by decide)
    intro k hk1 hk2; apply List.mem_range'.mpr; exact ⟨k-3,by omega,by omega⟩

end Erdos287
