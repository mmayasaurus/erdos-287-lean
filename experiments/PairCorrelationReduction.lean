module
public import OmissionCount
public import HarmonicWide
@[expose] public section
namespace Erdos287

/-- The analytic target is local, not an average: two adjacent
    eligible-prime multiples in the harmonic window suffice. -/
theorem eligible_pair_window (M d p q : Nat) (xs : List Nat)
    (hmax : ∀ e∈xs,e≤M) (hm : M∈xs)
    (hc : Counterexample xs)
    (hp : eligiblePrime M p) (hq : eligiblePrime M q)
    (hd : p∣d) (hd' : q∣d+1)
    (hhi : d+1≤M) (hB : 0<d/500)
    (hlo : M≤1358*(d/500)) : False := by
  obtain ⟨_,hpos,hgap,he⟩ := hc
  have hnd := smallGaps_nodup xs hgap
  have hpx : ∀ e∈xs,0<e := fun e h => by have := hpos e h;omega
  have hs := (unitSum_one_iff _ hpx).2 he
  have hx : d∉xs := fun h => eligible_prime_omits M p xs hp hnd hpx hmax hs d h hd
  have hy : d+1∉xs := fun h => eligible_prime_omits M q xs hq hnd hpx hmax hs (d+1) h hd'
  obtain ⟨u,hu,hul⟩ := harmonic_low_member_wide d M xs hnd hB hlo hmax hpx he
  have hl : u<d := Nat.lt_of_le_of_ne hul (fun e=>hx (e▸hu))
  have hr : d+1<M := Nat.lt_of_le_of_ne hhi (fun e=>hy (e.symm▸hm))
  exact no_internal_two_omissions xs d hgap ⟨u,hu,hl⟩ ⟨M,hm,hr⟩ hx hy

/-- Any positive local adjacent-pair count guarantees one usable witness.
    This form avoids relying on average density or a heuristic independence claim. -/
def eligibleSite (M d : Nat) : Prop := ∃ p : Nat, eligiblePrime M p ∧ p∣d

theorem local_pair_reduction (M : Nat) (xs : List Nat)
    (hmax : ∀ e∈xs,e≤M) (hm : M∈xs) (hc : Counterexample xs)
    (hlocal : ∃ d : Nat, 0<d/500 ∧ M≤1358*(d/500) ∧ d+1≤M ∧
      eligibleSite M d ∧ eligibleSite M (d+1)) : False := by
  obtain ⟨d,hB,hlo,hhi,⟨p,hp,hd⟩,⟨q,hq,hd'⟩⟩ := hlocal
  exact eligible_pair_window M d p q xs hmax hm hc hp hq hd hd' hhi hB hlo

#print axioms eligible_pair_window
#print axioms local_pair_reduction
end Erdos287
