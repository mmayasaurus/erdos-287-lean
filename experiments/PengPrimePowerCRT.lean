import PengFiniteEdgeGeneric
import Mathlib.Data.Nat.Factorization.Basic
namespace Erdos287
/-- Pairwise compatibility of edge constraints can be checked one
prime-power class at a time. All edges divisible by a fixed prime
power must start at the same residue; different classes may use
different residues. -/
theorem peng_prime_power_edge_iff {ι:Type*} [DecidableEq ι]
    (E:Finset ι) (a d:ι→ℕ) (hD:∀ i∈E,0<d i):
    (∀ i∈E,∀ j∈E,a i≡a j [MOD Nat.gcd (d i) (d j)]) ↔
      ∀ p:ℕ,p.Prime→∀ k:ℕ,0<k→∀ i∈E,∀ j∈E,
        p^k∣d i→p^k∣d j→a i≡a j [MOD p^k] := by
  constructor
  · intro h p hp k hk i hi j hj hdi hdj
    exact (h i hi j hj).of_dvd (Nat.dvd_gcd hdi hdj)
  · intro h
    have ordered (i j:ι) (hi:i∈E) (hj:j∈E) (hab:a i≤a j):a i≡a j [MOD Nat.gcd (d i) (d j)] := by
      let g:=Nat.gcd (d i) (d j)
      have hg:0<g:=Nat.gcd_pos_of_pos_left _ (hD i hi)
      apply (Nat.modEq_iff_dvd' hab).mpr
      by_cases hz:a j-a i=0
      · rw [hz];exact dvd_zero _
      apply (Nat.factorization_le_iff_dvd hg.ne' hz).mp
      intro p
      by_cases hp:p.Prime
      · let k:=g.factorization p
        by_cases hk:k=0
        · simp [←show k=g.factorization p by rfl,hk]
        · have hpg:p^k∣g:=(hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl
          have hmod:=h p hp k (Nat.pos_of_ne_zero hk) i hi j hj
            (hpg.trans (Nat.gcd_dvd_left _ _)) (hpg.trans (Nat.gcd_dvd_right _ _))
          exact (hp.pow_dvd_iff_le_factorization hz).mp ((Nat.modEq_iff_dvd' hab).mp hmod)
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    intro i hi j hj
    rcases le_total (a i) (a j) with hle|hle
    · exact ordered i j hi hj hle
    · simpa [Nat.gcd_comm (d i) (d j)] using (ordered j i hj hi hle).symm
#print axioms peng_prime_power_edge_iff
end Erdos287
