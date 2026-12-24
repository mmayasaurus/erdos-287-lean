module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique1279Certificate : ∀ ks∈choices (List.range' 11 12),
    (ks.map (fun c=>232792560/c)).sum%1279=0 → ks∈[[],[19, 21, 22]] := by decide +kernel
theorem unique1279AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,11*1279^(t+1)≤d) (hhi : ∀ d∈xs,d<23*1279^(t+1)) :
    quotientRow xs (1279^(t+1))∈[[],[19, 21, 22]] :=
  uniform_row_patterns xs 1279 t 11 12 232792560 [[],[19, 21, 22]]
    (by decide) (by decide +kernel) unique1279Certificate hg hpos he hlo hhi
#print axioms unique1279AllPowers
theorem unique971Certificate : ∀ ks∈choices (List.range' 9 11),
    (ks.map (fun c=>232792560/c)).sum%971=0 → ks∈[[],[17, 18, 19]] := by decide +kernel
theorem unique971AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,9*971^(t+1)≤d) (hhi : ∀ d∈xs,d<20*971^(t+1)) :
    quotientRow xs (971^(t+1))∈[[],[17, 18, 19]] :=
  uniform_row_patterns xs 971 t 9 11 232792560 [[],[17, 18, 19]]
    (by decide) (by decide +kernel) unique971Certificate hg hpos he hlo hhi
#print axioms unique971AllPowers
theorem unique857Certificate : ∀ ks∈choices (List.range' 1 11),
    (ks.map (fun c=>27720/c)).sum%857=0 → ks∈[[],[3, 8, 10, 11]] := by decide +kernel
theorem unique857AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*857^(t+1)≤d) (hhi : ∀ d∈xs,d<12*857^(t+1)) :
    quotientRow xs (857^(t+1))∈[[],[3, 8, 10, 11]] :=
  uniform_row_patterns xs 857 t 1 11 27720 [[],[3, 8, 10, 11]]
    (by decide) (by decide +kernel) unique857Certificate hg hpos he hlo hhi
#print axioms unique857AllPowers
theorem unique1291Certificate : ∀ ks∈choices (List.range' 1 11),
    (ks.map (fun c=>27720/c)).sum%1291=0 → ks∈[[],[4, 5, 9, 11]] := by decide +kernel
theorem unique1291AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1291^(t+1)≤d) (hhi : ∀ d∈xs,d<12*1291^(t+1)) :
    quotientRow xs (1291^(t+1))∈[[],[4, 5, 9, 11]] :=
  uniform_row_patterns xs 1291 t 1 11 27720 [[],[4, 5, 9, 11]]
    (by decide) (by decide +kernel) unique1291Certificate hg hpos he hlo hhi
#print axioms unique1291AllPowers
end Erdos287
