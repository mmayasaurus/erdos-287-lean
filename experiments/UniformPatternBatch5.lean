module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique887Certificate : ∀ ks∈choices (List.range' 1 10),
    (ks.map (fun c=>2520/c)).sum%887=0 → ks∈[[],[4, 5, 7, 9]] := by decide +kernel
theorem unique887AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*887^(t+1)≤d) (hhi : ∀ d∈xs,d<11*887^(t+1)) :
    quotientRow xs (887^(t+1))∈[[],[4, 5, 7, 9]] :=
  uniform_row_patterns xs 887 t 1 10 2520 [[],[4, 5, 7, 9]]
    (by decide) (by decide +kernel) unique887Certificate hg hpos he hlo hhi
#print axioms unique887AllPowers
theorem unique617Certificate : ∀ ks∈choices (List.range' 1 11),
    (ks.map (fun c=>27720/c)).sum%617=0 → ks∈[[],[5, 6, 7, 8, 10]] := by decide +kernel
theorem unique617AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*617^(t+1)≤d) (hhi : ∀ d∈xs,d<12*617^(t+1)) :
    quotientRow xs (617^(t+1))∈[[],[5, 6, 7, 8, 10]] :=
  uniform_row_patterns xs 617 t 1 11 27720 [[],[5, 6, 7, 8, 10]]
    (by decide) (by decide +kernel) unique617Certificate hg hpos he hlo hhi
#print axioms unique617AllPowers
theorem unique587Certificate : ∀ ks∈choices (List.range' 7 9),
    (ks.map (fun c=>360360/c)).sum%587=0 → ks∈[[],[13, 14, 15]] := by decide +kernel
theorem unique587AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,7*587^(t+1)≤d) (hhi : ∀ d∈xs,d<16*587^(t+1)) :
    quotientRow xs (587^(t+1))∈[[],[13, 14, 15]] :=
  uniform_row_patterns xs 587 t 7 9 360360 [[],[13, 14, 15]]
    (by decide) (by decide +kernel) unique587Certificate hg hpos he hlo hhi
#print axioms unique587AllPowers
theorem unique223Certificate : ∀ ks∈choices (List.range' 3 8),
    (ks.map (fun c=>2520/c)).sum%223=0 → ks∈[[],[7, 9, 10]] := by decide +kernel
theorem unique223AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,3*223^(t+1)≤d) (hhi : ∀ d∈xs,d<11*223^(t+1)) :
    quotientRow xs (223^(t+1))∈[[],[7, 9, 10]] :=
  uniform_row_patterns xs 223 t 3 8 2520 [[],[7, 9, 10]]
    (by decide) (by decide +kernel) unique223Certificate hg hpos he hlo hhi
#print axioms unique223AllPowers
end Erdos287
