module
public import TwoPatternMass
public import Uniform449Pattern
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
theorem uniform449_exact_mass (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hp : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,2*449^(t+1)≤d) (hhi : ∀ d∈xs,d<11*449^(t+1)) :
    unitSum (xs.filter (fun d=>decide (449^(t+1)∣d)))=0 ∨
    unitSum (xs.filter (fun d=>decide (449^(t+1)∣d)))=
      (449:ℚ)/(840*(449^(t+1):Nat)) := by
  have hpat : quotientRow xs (449^(t+1))∈[[],[6,7,8,10]] := by
    simpa using uniform449_pattern xs t hg hp he hlo hhi
  have h := two_pattern_mass xs [6,7,8,10] (449^(t+1)) (Nat.pow_pos (by decide)) hp hpat
  have hval : unitSum [6,7,8,10]=(449:ℚ)/840 := by decide +kernel
  rw [hval,div_div] at h
  exact h
#print axioms uniform449_exact_mass
end Erdos287
