import CompactAllFiniteTargetMass
import CompactRatDenClear
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- Strict near misses on either side of one can satisfy any finite
selection of full prime-power checks. -/
theorem strict_near_both (H N:ℕ):
    ∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,p.Prime→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      bandMass S<1 ∧ 1-bandMass S≤(1:ℚ)/(N+1) := by
  let K:=100*(N+1)
  let z:ℚ:=1-2/((K:ℚ)+1)
  have hK:(0:ℚ)<(K:ℚ)+1:=by positivity
  have hN:(0:ℚ)<(N:ℚ)+1:=by positivity
  have hlarge:(100:ℚ)≤K:=by dsimp [K];push_cast;linarith
  have hz:49/50≤z∧z≤6/5:=by
    dsimp [z]
    have hh:2/((K:ℚ)+1)≤1/50:=by apply (div_le_iff₀ hK).2;linarith
    have hh':0≤(2:ℚ)/((K:ℚ)+1):=by positivity
    constructor <;> linarith
  obtain ⟨B,hB,S,hS,hg,hdiv,herr⟩:=all_finite_prime_target_mass H K z hz
  refine ⟨B,by dsimp [K] at hB;omega,S,hS,hg,hdiv,?_,?_⟩
  · rw [abs_le] at herr
    dsimp [z] at herr
    have hh:(0:ℚ)<1/((K:ℚ)+1):=by positivity
    have he:(2:ℚ)/((K:ℚ)+1)=2*(1/((K:ℚ)+1)):=by ring
    rw [he] at herr
    linarith
  · have hh: (3:ℚ)/((K:ℚ)+1)≤1/((N:ℚ)+1):=by
      rw [div_le_div_iff₀ hK hN]
      dsimp [K];push_cast;linarith
    rw [abs_le] at herr
    dsimp [z] at herr
    have he:(2:ℚ)/((K:ℚ)+1)=2*(1/((K:ℚ)+1)):=by ring
    have he':(3:ℚ)/((K:ℚ)+1)=3*(1/((K:ℚ)+1)):=by ring
    rw [he] at herr;rw [he'] at hh
    linarith

theorem strict_near_above (H N:ℕ):
    ∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,p.Prime→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      1<bandMass S ∧ bandMass S-1≤(1:ℚ)/(N+1) := by
  let K:=100*(N+1)
  let z:ℚ:=1+2/((K:ℚ)+1)
  have hK:(0:ℚ)<(K:ℚ)+1:=by positivity
  have hN:(0:ℚ)<(N:ℚ)+1:=by positivity
  have hlarge:(100:ℚ)≤K:=by dsimp [K];push_cast;linarith
  have hz:49/50≤z∧z≤6/5:=by
    dsimp [z]
    have hh:2/((K:ℚ)+1)≤1/50:=by apply (div_le_iff₀ hK).2;linarith
    have hh':0≤(2:ℚ)/((K:ℚ)+1):=by positivity
    constructor <;> linarith
  obtain ⟨B,hB,S,hS,hg,hdiv,herr⟩:=all_finite_prime_target_mass H K z hz
  refine ⟨B,by dsimp [K] at hB;omega,S,hS,hg,hdiv,?_,?_⟩
  · rw [abs_le] at herr
    dsimp [z] at herr
    have hh:(0:ℚ)<1/((K:ℚ)+1):=by positivity
    have he:(2:ℚ)/((K:ℚ)+1)=2*(1/((K:ℚ)+1)):=by ring
    rw [he] at herr
    linarith
  · have hh: (3:ℚ)/((K:ℚ)+1)≤1/((N:ℚ)+1):=by
      rw [div_le_div_iff₀ hK hN]
      dsimp [K];push_cast;linarith
    rw [abs_le] at herr
    dsimp [z] at herr
    have he:(2:ℚ)/((K:ℚ)+1)=2*(1/((K:ℚ)+1)):=by ring
    have he':(3:ℚ)/((K:ℚ)+1)=3*(1/((K:ℚ)+1)):=by ring
    rw [he] at herr;rw [he'] at hh
    linarith

#print axioms strict_near_both
#print axioms strict_near_above
end Erdos287.FreeLayerLift
