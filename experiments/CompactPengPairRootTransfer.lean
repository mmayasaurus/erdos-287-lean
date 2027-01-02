import CompactPengPairDispersionIdentity
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The extra sieve divisor is incorporated in the existing second
coordinate by an LCM. This is exact, including non-coprime inputs. -/
def compactRootAugment {k:ℕ} (d:Fin k→ℕ) (j:Fin k) (q:ℕ):Fin k→ℕ :=
  Function.update d j (Nat.lcm (d j) q)

theorem compact_root_augmented_dvd {k:ℕ} (A:Fin k→ℕ) (d f:Fin k→ℕ) (j:Fin k) (q r:ℕ):
    (∀ l,Nat.lcm (compactRootAugment d j q l) (f l)∣A l*r+1)↔
      (∀ l,Nat.lcm (d l) (f l)∣A l*r+1)∧ q∣A j*r+1:=by
  unfold compactRootAugment
  constructor
  · intro h
    refine ⟨fun l=>?_,?_⟩
    · by_cases hl:l=j
      · subst l
        have H:=h j
        rw [Function.update_self] at H
        exact Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_left _ _).trans H))
          ((Nat.dvd_lcm_right _ _).trans H)
      · simpa only [Function.update_of_ne hl] using h l
    · have H:=h j;rw [Function.update_self] at H
      exact (Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_left _ _).trans H)
  · rintro ⟨h,hq⟩ l
    by_cases hl:l=j
    · subst l
      rw [Function.update_self]
      exact Nat.lcm_dvd (Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans (h j)) hq) ((Nat.dvd_lcm_right _ _).trans (h j))
    · simpa only [Function.update_of_ne hl] using h l

theorem compact_root_augmented_squarefree {k:ℕ} (d:Fin k→ℕ) (j:Fin k) (q:ℕ)
    (hd:∀ i,Squarefree (d i)) (hq:Squarefree q):
    ∀ i,Squarefree (compactRootAugment d j q i):=by
  intro i
  unfold compactRootAugment
  by_cases hi:i=j
  · subst i
    rw [Function.update_self]
    apply (Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero (hd j).ne_zero hq.ne_zero)).mpr
    intro p
    rw [Nat.factorization_lcm (hd j).ne_zero hq.ne_zero,Finsupp.sup_apply]
    exact sup_le ((Nat.squarefree_iff_factorization_le_one (hd j).ne_zero).mp (hd j) p) ((Nat.squarefree_iff_factorization_le_one hq.ne_zero).mp hq p)
  · rw [Function.update_of_ne hi]
    exact hd i

/-- Unfused arithmetic source for a single marked root of the second form;
its exact expansion reuses the capped physical coefficients. -/
def compactPairLogRootMass {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (q:ℕ):ℝ:=
  ∑ r∈Finset.Ioc L R,if W∣r∧(A i*r+1).Prime∧q∣A j*r+1
    then Real.log (A i*r+1)*compactSieveSquare A lam r else 0

theorem compact_log_root_expansion {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (q:ℕ):
    compactPairLogRootMass A W L R i j lam q=
      ∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*
        compactPrimePairCount A W L R i (compactRootAugment d j q) f:=by
  classical
  unfold compactPairLogRootMass compactSieveSquare compactPrimePairCount
  simp_rw [compact_root_augmented_dvd,Finset.mul_sum,Finset.sum_comm (s:=lam.support) (t:=Finset.Ioc L R)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [pow_two,Finset.sum_mul_sum]
  by_cases H:W∣r∧(A i*r+1).Prime∧q∣A j*r+1
  · rw [if_pos H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    have hiff:(∀ l,Nat.lcm (d l) (f l)∣A l*r+1)↔(∀ l,d l∣A l*r+1)∧(∀ l,f l∣A l*r+1):=by
      constructor
      · intro H;exact ⟨fun l=>(Nat.dvd_lcm_left _ _).trans (H l),fun l=>(Nat.dvd_lcm_right _ _).trans (H l)⟩
      · intro H l; exact Nat.lcm_dvd (H.1 l) (H.2 l)
    simp only [hiff]
    by_cases hD:∀ l,d l∣A l*r+1 <;> by_cases hF:∀ l,f l∣A l*r+1 <;> simp [H.1,H.2.1,H.2.2,hD,hF] <;> ring
  · rw [if_neg H]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro f hf
    have hn:¬(W∣r ∧ ((∀ l,Nat.lcm (d l) (f l)∣A l*r+1)∧q∣A j*r+1)∧(A i*r+1).Prime):=by tauto
    simp [hn]
#print axioms compact_root_augmented_dvd
#print axioms compact_root_augmented_squarefree
#print axioms compact_log_root_expansion
end
end Erdos287.CompactPole
