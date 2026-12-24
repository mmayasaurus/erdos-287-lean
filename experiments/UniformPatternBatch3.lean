module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique101Certificate : ∀ ks∈choices (List.range' 1 8),
    (ks.map (fun c=>840/c)).sum%101=0 → ks∈[[],[3, 7, 8]] := by decide +kernel
theorem unique101AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*101^(t+1)≤d) (hhi : ∀ d∈xs,d<9*101^(t+1)) :
    quotientRow xs (101^(t+1))∈[[],[3, 7, 8]] :=
  uniform_row_patterns xs 101 t 1 8 840 [[],[3, 7, 8]]
    (by decide) (by decide +kernel) unique101Certificate hg hpos he hlo hhi
#print axioms unique101AllPowers
theorem unique691Certificate : ∀ ks∈choices (List.range' 8 11),
    (ks.map (fun c=>12252240/c)).sum%691=0 → ks∈[[],[11, 17, 18]] := by decide +kernel
theorem unique691AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,8*691^(t+1)≤d) (hhi : ∀ d∈xs,d<19*691^(t+1)) :
    quotientRow xs (691^(t+1))∈[[],[11, 17, 18]] :=
  uniform_row_patterns xs 691 t 8 11 12252240 [[],[11, 17, 18]]
    (by decide) (by decide +kernel) unique691Certificate hg hpos he hlo hhi
#print axioms unique691AllPowers
theorem unique431Certificate : ∀ ks∈choices (List.range' 5 9),
    (ks.map (fun c=>360360/c)).sum%431=0 → ks∈[[],[11, 12, 13]] := by decide +kernel
theorem unique431AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,5*431^(t+1)≤d) (hhi : ∀ d∈xs,d<14*431^(t+1)) :
    quotientRow xs (431^(t+1))∈[[],[11, 12, 13]] :=
  uniform_row_patterns xs 431 t 5 9 360360 [[],[11, 12, 13]]
    (by decide) (by decide +kernel) unique431Certificate hg hpos he hlo hhi
#print axioms unique431AllPowers
theorem unique479Certificate : ∀ ks∈choices (List.range' 6 10),
    (ks.map (fun c=>360360/c)).sum%479=0 → ks∈[[],[11, 13, 14]] := by decide +kernel
theorem unique479AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,6*479^(t+1)≤d) (hhi : ∀ d∈xs,d<16*479^(t+1)) :
    quotientRow xs (479^(t+1))∈[[],[11, 13, 14]] :=
  uniform_row_patterns xs 479 t 6 10 360360 [[],[11, 13, 14]]
    (by decide) (by decide +kernel) unique479Certificate hg hpos he hlo hhi
#print axioms unique479AllPowers
end Erdos287
