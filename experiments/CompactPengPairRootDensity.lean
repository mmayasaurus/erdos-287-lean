import CompactPengPairShortRoots
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- For sieve primes outside the pre-sieve and every original divisor,
the enlarged density factor is exactly the original density divided by
the new totient. Thus no independence approximation is needed at a
compatible, disjoint root. -/
theorem compact_new_root_density {k:ℕ} (W q:ℕ) (d f:Fin k→ℕ) (j:Fin k)
    (hAllowed:compactTupleAllowed W (d,f)) (hq:Squarefree q) (hWq:q.Coprime W)
    (hdis:∀ l,q.Coprime (Nat.lcm (d l) (f l))):
    compactPrimeDensity W (compactRootAugment d j q) f=compactPrimeDensity W d f/(q.totient:ℝ):=by
  classical
  let D:=compactRootAugment d j q
  have hD(l:Fin k):l≠j→D l=d l:=fun hl=>Function.update_of_ne hl _ _
  have hDj:D j=Nat.lcm (d j) q:=Function.update_self _ _ _
  have hC:(d j).Coprime q:=(hdis j).symm.of_dvd_left (Nat.dvd_lcm_left _ _)
  have hDj' : Nat.lcm (D j) (f j)=q*Nat.lcm (d j) (f j):=by
    rw [hDj,Nat.lcm_assoc,Nat.lcm_comm q (f j),←Nat.lcm_assoc, (hdis j).symm.lcm_eq_mul,Nat.mul_comm]
  have hAllow:compactTupleAllowed W (D,f):=by
    refine ⟨fun l=>⟨compact_root_augmented_squarefree d j q (fun i=>(hAllowed.1 i).1) hq l,(hAllowed.1 l).2⟩,?_,?_⟩
    · intro l
      refine ⟨?_,(hAllowed.2.1 l).2⟩
      change (D l).Coprime W
      by_cases hl:l=j
      · subst l
        rw [hDj,hC.lcm_eq_mul]
        exact (hAllowed.2.1 j).1.mul_left hWq
      · rw [hD l hl]
        exact (hAllowed.2.1 l).1
    · intro l m hlm
      change (Nat.lcm (D l) (f l)).Coprime (Nat.lcm (D m) (f m))
      by_cases hl:l=j
      · subst l
        rw [hDj',hD m (Ne.symm hlm)]
        exact (hdis m).mul_left (hAllowed.2.2 hlm)
      · by_cases hm:m=j
        · subst m
          rw [hD l hl,hDj']
          exact (hdis l).symm.mul_right (hAllowed.2.2 hlm)
        · rw [hD l hl,hD m hm]
          exact hAllowed.2.2 hlm
  have hprod:(∏ l,((Nat.lcm (D l) (f l)).totient:ℝ))=
      (q.totient:ℝ)*(∏ l,((Nat.lcm (d l) (f l)).totient:ℝ)):=by
    calc
      _=(Nat.lcm (D j) (f j)).totient*(∏ l∈univ.erase j,((Nat.lcm (D l) (f l)).totient:ℝ)) := by
        exact (Finset.mul_prod_erase (univ:Finset (Fin k)) (fun l=>((Nat.lcm (D l) (f l)).totient:ℝ)) (mem_univ j)).symm
      _= ((q.totient:ℝ)*((Nat.lcm (d j) (f j)).totient:ℝ))*
          (∏ l∈univ.erase j,((Nat.lcm (d l) (f l)).totient:ℝ)):=by
        rw [hDj',Nat.totient_mul (hdis j),Nat.cast_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro l hl
        rw [hD l (mem_erase.mp hl).1]
      _=_:=by rw [mul_assoc];congr 1;exact Finset.mul_prod_erase _ _ (mem_univ j)
  change compactPrimeDensity W D f=_
  unfold compactPrimeDensity
  rw [if_pos hAllow,if_pos hAllowed,hprod]
  ring
#print axioms compact_new_root_density
end
end Erdos287.CompactPole
