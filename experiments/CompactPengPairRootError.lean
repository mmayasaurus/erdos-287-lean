import CompactPengPairRootTransfer
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000

/-- The same progression estimate treats root restrictions without a
new analytic hypothesis exactly when the enlarged modulus stays in range. -/
theorem compact_log_root_error {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (q:ℕ) (hq:Squarefree q) (hij:i≠j)
    (hW:0<W) (hA:compactSlopeConditions A W)
    (hshape:∀ d∈lam.support,(∀ l,Squarefree (d l))∧d i=1)
    (hLR:L≤R)
    (hQ:∀ d∈lam.support,∀ f∈lam.support,
      A i*W*(∏ l,Nat.lcm (compactRootAugment d j q l) (f l))≤A i*L+1)
    (E:ℝ) (hE:0≤E)
    (hTh:compactThetaBound (A i*L+1) (A i*R+1) E):
    |compactPairLogRootMass A W L R i j lam q-((R:ℝ)-L)*
      (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)|≤
      E*(∑ d∈lam.support,|lam d|)^2:=by
  have H(d:Fin k→ℕ)(hd:d∈lam.support)(f:Fin k→ℕ)(hf:f∈lam.support):
      |compactPrimePairCount A W L R i (compactRootAugment d j q) f-
        ((R:ℝ)-L)*compactPrimeDensity W (compactRootAugment d j q) f|≤E:=by
    have hdi:compactRootAugment d j q i=1:=by unfold compactRootAugment;rw [Function.update_of_ne hij];exact (hshape d hd).2
    exact compact_pair_theta_error A W L R i _ _ hW hA
      (compact_root_augmented_squarefree d j q (hshape d hd).1 hq) (hshape f hf).1 hdi (hshape f hf).2 hLR (hQ d hd f hf) E hE hTh
  rw [compact_log_root_expansion]
  have he:(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimePairCount A W L R i (compactRootAugment d j q) f)-
    ((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)=
     ∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*(compactPrimePairCount A W L R i (compactRootAugment d j q) f-
       ((R:ℝ)-L)*compactPrimeDensity W (compactRootAugment d j q) f):=by
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    ring
  rw [he]
  exact compact_weighted_double_error_le lam.support lam _ H

theorem compact_root_augmented_product_bound {k:ℕ} (d f:Fin k→ℕ) (j:Fin k) (q:ℕ):
    (∏ l,Nat.lcm (compactRootAugment d j q l) (f l))≤q*(∏ l,Nat.lcm (d l) (f l)):=by
  classical
  have hs:∏ l,Nat.lcm (compactRootAugment d j q l) (f l)=
      (Nat.lcm (Nat.lcm (d j) q) (f j))*(∏ l∈(Finset.univ.erase j),Nat.lcm (d l) (f l)):=by
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    unfold compactRootAugment
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  rw [hs]
  have hL:Nat.lcm (Nat.lcm (d j) q) (f j)≤q*Nat.lcm (d j) (f j):=by
    by_cases h0:q=0∨d j=0∨f j=0
    · rcases h0 with h|h|h <;> simp [h]
    · have hd:0<d j:=Nat.pos_of_ne_zero (by tauto)
      have hf:0<f j:=Nat.pos_of_ne_zero (by tauto)
      have hq:0<q:=Nat.pos_of_ne_zero (by tauto)
      apply Nat.le_of_dvd (Nat.mul_pos hq (Nat.lcm_pos hd hf))
      exact Nat.lcm_dvd (Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans (dvd_mul_left _ _)) (dvd_mul_right _ _))
        ((Nat.dvd_lcm_right _ _).trans (dvd_mul_left _ _))
  calc
    _≤(q*Nat.lcm (d j) (f j))*(∏ l∈Finset.univ.erase j,Nat.lcm (d l) (f l)):=Nat.mul_le_mul_right _ hL
    _=_:=by rw [mul_assoc]; congr 1; exact Finset.mul_prod_erase (Finset.univ:Finset (Fin k)) (fun l=>Nat.lcm (d l) (f l)) (Finset.mem_univ j)
#print axioms compact_log_root_error
#print axioms compact_root_augmented_product_bound
end
end Erdos287.CompactPole
