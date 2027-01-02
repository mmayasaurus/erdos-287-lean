import CompactPengPairRootDensity
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- General density rule: if a new root has a prime in another coordinate,
the augmented system is impossible. Otherwise its density is divided by
the totient of the part of q not already enforced in the marked row. -/
theorem compact_root_density_collision {k:ℕ} (W q:ℕ) (d f:Fin k→ℕ) (j l:Fin k)
    (hl:l≠j) (hbad:¬q.Coprime (Nat.lcm (d l) (f l))):
    compactPrimeDensity W (compactRootAugment d j q) f=0:=by
  classical
  unfold compactPrimeDensity
  rw [if_neg]
  intro H
  have H':(Nat.lcm (compactRootAugment d j q j) (f j)).Coprime
      (Nat.lcm (compactRootAugment d j q l) (f l)):=H.2.2 (Ne.symm hl)
  unfold compactRootAugment at H'
  rw [Function.update_self,Function.update_of_ne hl] at H'
  exact hbad (H'.of_dvd_left ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)))

theorem compact_root_density_unchanged {k:ℕ} (W q:ℕ) (d f:Fin k→ℕ) (j:Fin k)
    (hAllowed:compactTupleAllowed W (d,f)) (hq:Squarefree q) (hWq:q.Coprime W)
    (hdiv:q∣Nat.lcm (d j) (f j)):
    compactPrimeDensity W (compactRootAugment d j q) f=compactPrimeDensity W d f:=by
  classical
  let D:=compactRootAugment d j q
  have hdj:D j=Nat.lcm (d j) q:=Function.update_self _ _ _
  have heq:∀ l,Nat.lcm (D l) (f l)=Nat.lcm (d l) (f l):=by
    intro l
    by_cases hl:l=j
    · subst l
      rw [hdj,Nat.lcm_assoc,Nat.lcm_comm q (f j),←Nat.lcm_assoc,Nat.lcm_eq_left hdiv]
    · unfold D compactRootAugment
      rw [Function.update_of_ne hl]
  have hAllowed':compactTupleAllowed W (D,f):=by
    refine ⟨fun l=>⟨compact_root_augmented_squarefree d j q (fun i=>(hAllowed.1 i).1) hq l,(hAllowed.1 l).2⟩,?_,?_⟩
    · intro l
      refine ⟨?_,(hAllowed.2.1 l).2⟩
      change (D l).Coprime W
      have H: (Nat.lcm (d l) (f l)).Coprime W:=
        ((hAllowed.2.1 l).1.mul_left (hAllowed.2.1 l).2).of_dvd_left (Nat.lcm_dvd_mul _ _)
      rw [←heq l] at H
      exact H.of_dvd_left (Nat.dvd_lcm_left _ _)
    · intro l m hlm
      change (Nat.lcm (D l) (f l)).Coprime (Nat.lcm (D m) (f m))
      rw [heq l,heq m]
      exact hAllowed.2.2 hlm
  change compactPrimeDensity W D f=_
  unfold compactPrimeDensity
  rw [if_pos hAllowed',if_pos hAllowed]
  simp_rw [heq]
#print axioms compact_root_density_collision
#print axioms compact_root_density_unchanged
end
end Erdos287.CompactPole
