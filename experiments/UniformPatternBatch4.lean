module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique1201Certificate : ∀ ks∈choices (List.range' 1 12),
    (ks.map (fun c=>27720/c)).sum%1201=0 → ks∈[[],[6, 7, 8, 9, 10, 11]] := by decide +kernel
theorem unique1201AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1201^(t+1)≤d) (hhi : ∀ d∈xs,d<13*1201^(t+1)) :
    quotientRow xs (1201^(t+1))∈[[],[6, 7, 8, 9, 10, 11]] :=
  uniform_row_patterns xs 1201 t 1 12 27720 [[],[6, 7, 8, 9, 10, 11]]
    (by decide) (by decide +kernel) unique1201Certificate hg hpos he hlo hhi
#print axioms unique1201AllPowers
theorem unique37Certificate : ∀ ks∈choices (List.range' 1 7),
    (ks.map (fun c=>420/c)).sum%37=0 → ks∈[[],[4, 5, 6]] := by decide +kernel
theorem unique37AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*37^(t+1)≤d) (hhi : ∀ d∈xs,d<8*37^(t+1)) :
    quotientRow xs (37^(t+1))∈[[],[4, 5, 6]] :=
  uniform_row_patterns xs 37 t 1 7 420 [[],[4, 5, 6]]
    (by decide) (by decide +kernel) unique37Certificate hg hpos he hlo hhi
#print axioms unique37AllPowers
theorem unique1423Certificate : ∀ ks∈choices (List.range' 1 11),
    (ks.map (fun c=>27720/c)).sum%1423=0 → ks∈[[],[4, 6, 9, 10, 11]] := by decide +kernel
theorem unique1423AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1423^(t+1)≤d) (hhi : ∀ d∈xs,d<12*1423^(t+1)) :
    quotientRow xs (1423^(t+1))∈[[],[4, 6, 9, 10, 11]] :=
  uniform_row_patterns xs 1423 t 1 11 27720 [[],[4, 6, 9, 10, 11]]
    (by decide) (by decide +kernel) unique1423Certificate hg hpos he hlo hhi
#print axioms unique1423AllPowers
theorem unique1879Certificate : ∀ ks∈choices (List.range' 1 12),
    (ks.map (fun c=>27720/c)).sum%1879=0 → ks∈[[],[5, 6, 7, 8, 9]] := by decide +kernel
theorem unique1879AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,1*1879^(t+1)≤d) (hhi : ∀ d∈xs,d<13*1879^(t+1)) :
    quotientRow xs (1879^(t+1))∈[[],[5, 6, 7, 8, 9]] :=
  uniform_row_patterns xs 1879 t 1 12 27720 [[],[5, 6, 7, 8, 9]]
    (by decide) (by decide +kernel) unique1879Certificate hg hpos he hlo hhi
#print axioms unique1879AllPowers
end Erdos287
