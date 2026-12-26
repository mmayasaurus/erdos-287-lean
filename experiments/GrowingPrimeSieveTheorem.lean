import JointLogarithmicPrimeRate
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- At all sufficiently large r there exists a set of r watched
primes ≤r² such that, at every scale M≥4^r, joint full-precision
feasibility is exactly a test on at most 4^r high sites.
The sharper explicit K remains in the deletion budget. -/
theorem eventually_growing_prime_sieve :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(2*r)≤M→
      ∃ h:ℕ→ℕ,
        let I:=Finset.Icc a M
        let H:=highCarrierSupport I P (fun p=>p^h p)
        H.card≤2^(2*r) ∧
        ((∃ A⊆I,gapSafe A a M ∧
          (∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ∧
          (I\A).card≤2^(2*r)+∑ p∈P,(h p-1)) ↔
         (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
           ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n)) := by
  classical
  filter_upwards [eventually_prime_count_quadratic,eventually_sieved_rate_budget,eventually_gt_atTop (0:ℕ)] with r hπ hb hr
  have hcard:r≤(Nat.primesLE (r^2)).card:=by rwa [Nat.primesLE_card_eq_primeCounting]
  obtain ⟨P,hPsub,hPcard⟩:=Finset.exists_subset_card_eq hcard
  have hP:∀ p∈P,p.Prime ∧ p≤r^2:=fun p hp=>⟨Nat.prime_of_mem_primesLE (hPsub hp),Nat.le_of_mem_primesLE (hPsub hp)⟩
  have hPne:P.Nonempty:=Finset.card_pos.mp (by rw [hPcard];exact hr)
  refine ⟨P,hPcard,hP,?_⟩
  intro a M ha hwide hM
  dsimp only at hb
  have hA:4*r^2*r=4*r^3:=by ring
  let C:=4*r^3
  let K:=max ((64*C*r)^2) (16*C*2^r)
  have hC:∀ p∈P,4*p*P.card≤C:=by
    intro p hp
    rw [hPcard]; dsimp [C]; rw [←hA]
    exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 (hP p hp).2)
  have hK:(64*C*P.card)^2≤K:=by rw [hPcard];exact le_max_left _ _
  have hKexp:16*C*2^P.card≤K:=by rw [hPcard];exact le_max_right _ _
  have hM'':16*P.card*K*C≤M:=by rw [hPcard];exact hb.1.trans hM
  obtain ⟨h,hh⟩:=joint_sieved_cutoff_exists P M K C (fun p hp=>(hP p hp).1) hPne hC hK hM''
  have hc:=joint_cutoff_card P a M K h ha (fun p hp=>⟨(hh p hp).1,(hh p hp).2.2.2.1⟩)
  have hcount:P.card*K≤2^(2*r):=by rw [hPcard];exact hb.2
  refine ⟨h,hc.trans hcount,?_⟩
  constructor
  · rintro ⟨S,hS,hgap,hpass,_⟩
    exact joint_high_test_necessary S (Finset.Icc a M) P M a h rfl ha hS hgap
        (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1⟩) hpass
  · intro hF
    obtain ⟨S,hS,hgap,hpass,hdel⟩:=(joint_sieved_sparse_feasibility P h a M K C ha hwide hh hC hK hKexp hM'').mpr hF
    exact ⟨S,hS,hgap,hpass,hdel.trans (Nat.add_le_add_right hcount _)⟩
#print axioms eventually_growing_prime_sieve
end Erdos287
