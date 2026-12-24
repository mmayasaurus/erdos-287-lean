module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique1103Certificate : ∀ ks∈choices (List.range' 2 12),
    (ks.map (fun c=>360360/c)).sum%1103=0 → ks∈[[],[5, 9, 12, 13]] := by decide +kernel
theorem unique1103AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,2*1103^(t+1)≤d) (hhi : ∀ d∈xs,d<14*1103^(t+1)) :
    quotientRow xs (1103^(t+1))∈[[],[5, 9, 12, 13]] :=
  uniform_row_patterns xs 1103 t 2 12 360360 [[],[5, 9, 12, 13]]
    (by decide) (by decide +kernel) unique1103Certificate hg hpos he hlo hhi
#print axioms unique1103AllPowers
theorem unique1117Certificate : ∀ ks∈choices (List.range' 11 11),
    (ks.map (fun c=>232792560/c)).sum%1117=0 → ks∈[[],[17, 20, 21]] := by decide +kernel
theorem unique1117AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,11*1117^(t+1)≤d) (hhi : ∀ d∈xs,d<22*1117^(t+1)) :
    quotientRow xs (1117^(t+1))∈[[],[17, 20, 21]] :=
  uniform_row_patterns xs 1117 t 11 11 232792560 [[],[17, 20, 21]]
    (by decide) (by decide +kernel) unique1117Certificate hg hpos he hlo hhi
#print axioms unique1117AllPowers
theorem unique701Certificate : ∀ ks∈choices (List.range' 8 11),
    (ks.map (fun c=>12252240/c)).sum%701=0 → ks∈[[],[13, 16, 17]] := by decide +kernel
theorem unique701AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,8*701^(t+1)≤d) (hhi : ∀ d∈xs,d<19*701^(t+1)) :
    quotientRow xs (701^(t+1))∈[[],[13, 16, 17]] :=
  uniform_row_patterns xs 701 t 8 11 12252240 [[],[13, 16, 17]]
    (by decide) (by decide +kernel) unique701Certificate hg hpos he hlo hhi
#print axioms unique701AllPowers
theorem unique1627Certificate : ∀ ks∈choices (List.range' 1 10),
    (ks.map (fun c=>2520/c)).sum%1627=0 → ks∈[[],[6, 7, 8, 9, 10]] := by decide +kernel
theorem unique1627AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1627^(t+1)≤d) (hhi : ∀ d∈xs,d<11*1627^(t+1)) :
    quotientRow xs (1627^(t+1))∈[[],[6, 7, 8, 9, 10]] :=
  uniform_row_patterns xs 1627 t 1 10 2520 [[],[6, 7, 8, 9, 10]]
    (by decide) (by decide +kernel) unique1627Certificate hg hpos he hlo hhi
#print axioms unique1627AllPowers
end Erdos287
