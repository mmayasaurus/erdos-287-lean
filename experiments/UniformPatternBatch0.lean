module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique709Certificate : ∀ ks∈choices (List.range' 1 12),
    (ks.map (fun c=>27720/c)).sum%709=0 → ks∈[[],[6, 7, 9, 11]] := by decide +kernel
theorem unique709AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*709^(t+1)≤d) (hhi : ∀ d∈xs,d<13*709^(t+1)) :
    quotientRow xs (709^(t+1))∈[[],[6, 7, 9, 11]] :=
  uniform_row_patterns xs 709 t 1 12 27720 [[],[6, 7, 9, 11]]
    (by decide) (by decide +kernel) unique709Certificate hg hpos he hlo hhi
#print axioms unique709AllPowers
theorem unique1721Certificate : ∀ ks∈choices (List.range' 1 12),
    (ks.map (fun c=>27720/c)).sum%1721=0 → ks∈[[],[5, 7, 8, 11]] := by decide +kernel
theorem unique1721AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1721^(t+1)≤d) (hhi : ∀ d∈xs,d<13*1721^(t+1)) :
    quotientRow xs (1721^(t+1))∈[[],[5, 7, 8, 11]] :=
  uniform_row_patterns xs 1721 t 1 12 27720 [[],[5, 7, 8, 11]]
    (by decide) (by decide +kernel) unique1721Certificate hg hpos he hlo hhi
#print axioms unique1721AllPowers
theorem unique1459Certificate : ∀ ks∈choices (List.range' 1 12),
    (ks.map (fun c=>27720/c)).sum%1459=0 → ks∈[[],[5, 7, 8, 9]] := by decide +kernel
theorem unique1459AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1459^(t+1)≤d) (hhi : ∀ d∈xs,d<13*1459^(t+1)) :
    quotientRow xs (1459^(t+1))∈[[],[5, 7, 8, 9]] :=
  uniform_row_patterns xs 1459 t 1 12 27720 [[],[5, 7, 8, 9]]
    (by decide) (by decide +kernel) unique1459Certificate hg hpos he hlo hhi
#print axioms unique1459AllPowers
theorem unique1933Certificate : ∀ ks∈choices (List.range' 2 12),
    (ks.map (fun c=>360360/c)).sum%1933=0 → ks∈[[],[8, 9, 10, 13]] := by decide +kernel
theorem unique1933AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,2*1933^(t+1)≤d) (hhi : ∀ d∈xs,d<14*1933^(t+1)) :
    quotientRow xs (1933^(t+1))∈[[],[8, 9, 10, 13]] :=
  uniform_row_patterns xs 1933 t 2 12 360360 [[],[8, 9, 10, 13]]
    (by decide) (by decide +kernel) unique1933Certificate hg hpos he hlo hhi
#print axioms unique1933AllPowers
end Erdos287
