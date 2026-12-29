import CompactSparseBand
import CompactSparseUnbounded
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fullBand (X:ℕ):Finset ℕ := (Nat.primesLE (11*X/10)).filter (fun p=>X≤p)

theorem fullBand_props (X:ℕ) : ∀ p∈fullBand X,p.Prime ∧ X≤p ∧ 10*p≤11*X:=by
  intro p hp
  obtain ⟨hp,hlo⟩:=Finset.mem_filter.mp hp
  obtain ⟨hhi,hprime⟩:=Nat.mem_primesLE.mp hp
  exact ⟨hprime,hlo,by omega⟩

theorem fullBand_density : ∃ B:ℕ,∀ x:ℕ,B≤x →
    (x:ℝ)/2 ≤ ((fullBand (10*x)).card:ℝ)*Real.log (11*x) := by
  obtain ⟨B,hB⟩:=Erdos287.eventually_prime_count_band (10/11) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 1,?_⟩
  intro x hx
  obtain ⟨O,hcard,hO⟩:=hB (11*x) (by omega)
  have hsub:O⊆fullBand (10*x):=by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩:=hO p hp
    have hlo':(10*(x:ℝ))<(p:ℝ):=by push_cast at hlo; linarith
    have hhi':(p:ℝ)≤11*(x:ℝ):=by push_cast at hhi; linarith
    have hlon:10*x≤p:=by exact_mod_cast hlo'.le
    have hhin:p≤11*x:=by exact_mod_cast hhi'
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,hlon⟩
  have hle:(O.card:ℝ)≤(fullBand (10*x)).card:=by exact_mod_cast Finset.card_le_card hsub
  have hp: (1:ℝ)≤11*x:=by exact_mod_cast (show 1≤11*x by omega)
  have hh:=mul_le_mul_of_nonneg_right hle (Real.log_nonneg hp)
  push_cast at hcard
  norm_num at hcard
  linarith

theorem whole_band_near_one (F:TopMenuFamily) : ∃ B:ℕ,∀ x:ℕ,B≤x →
    ∃ G:TopMenuFamily, G.primes=F.primes∪fullBand (10*x) ∧
      (x:ℝ)/2≤((fullBand (10*x)).card:ℝ)*Real.log (11*x) ∧
      ∀ N:ℕ,∃ A>N,∃ S⊆Finset.Icc ((A+4)/5) A,compactGapSafe S ((A+4)/5) A ∧
        (∀ p∈G.primes,(p:ℤ)^(Nat.log p A)∣∑ d∈S,((evenD A/d:ℕ):ℤ)) ∧
        |bandMass S-1|≤(1:ℚ)/(N+1) := by
  obtain ⟨B,hB⟩:=fullBand_density
  let L:=F.primes.sup id
  refine ⟨B+(1000*F.oldProduct)^6+L+14,?_⟩
  intro x hx
  have hbig:(1000*F.oldProduct)^6≤10*x:=by omega
  have hmin:13≤10*x:=by omega
  have hOld:∀ q∈F.primes,q<10*x:=by
    intro q hq
    have hq':q≤L:=Finset.le_sup (f:=id) hq
    omega
  let G:=F.appendBand (fullBand (10*x)) (10*x) (fullBand_props _) hbig hmin hOld
  exact ⟨G,rfl,hB x (by omega),G.bounded_arbitrarily_near_one⟩

#print axioms fullBand_density
#print axioms whole_band_near_one
end Erdos287.FreeLayerLift.TopMenuFamily
