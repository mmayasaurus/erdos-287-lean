import FullPrecisionSmallCore
import JointLogarithmicPrimeRate
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1500000

/-- Convenient eventually valid square budget for the growing
prime set. M≥16^r absorbs the square of the high cutoff. -/
theorem eventually_square_sieve_budget :
    ∀ᶠ r:ℕ in atTop,
      let A:=4*r^3
      let K:=max ((64*A*r)^2) (16*A*2^r)
      16*r*K*A≤2^(4*r) ∧ K*K<2^(4*r) := by
  filter_upwards [eventually_sieved_rate_budget,eventually_poly_le_pow_two 8 65536,
    eventually_poly_le_pow_two 3 128,eventually_gt_atTop (0:ℕ)] with r hb hpoly hexp hr
  dsimp only at hb ⊢
  have hp:0<(2:ℕ)^r:=by positivity
  have h1:((64*(4*r^3)*r)^2)≤2^r:=by
    rw [show (64*(4*r^3)*r)^2=65536*r^8 by ring]
    exact hpoly
  have h2:16*(4*r^3)*2^r<2^(2*r):=by
    rw [show 16*(4*r^3)*2^r=64*r^3*2^r by ring,show 2^(2*r)=2^r*2^r by rw [Nat.mul_comm,pow_mul,pow_two]]
    apply Nat.mul_lt_mul_of_pos_right _ hp
    have hh:0<r^3:=by positivity
    omega
  have hlt:2^r<2^(2*r):=Nat.pow_lt_pow_right (by decide) (by omega)
  have hk:max ((64*(4*r^3)*r)^2) (16*(4*r^3)*2^r)<2^(2*r):=max_lt (h1.trans_lt hlt) h2
  have hle:2^(2*r)≤2^(4*r):=Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hb.1.trans hle,?_⟩
  rw [show 2^(4*r)=2^(2*r)*2^(2*r) by rw [show 4*r=2*r+2*r by omega,pow_add]]
  exact Nat.mul_self_lt_mul_self hk

/-- Prime number theorem + sieve + small-core reduction give an
exact coupled test of polynomial size for a logarithmically
growing collection of watched primes at all sufficiently large scales. -/
theorem eventually_growing_small_core :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(4*r)≤M→
      ∃ h:ℕ→ℕ,
        let I:=Finset.Icc a M
        let Q:=fun p=>p^h p
        let H:=highCarrierSupport I P Q
        ∃ C⊆H,∃ t:ℕ→ℕ,
          let T:=C∪P.biUnion (fun p=>(highRow I Q p).filter (fun n=>p^t p∣n))
          T.card≤2*r*(r-1)+2+4*r*(r^2+2*r+1) ∧
          ((∃ S⊆I,gapSafe S a M ∧
            ∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ↔
           (∃ U⊆C,(a∈H→a∈U) ∧ (M∈H→M∈U) ∧
              (∀ n∈C,n+1∈C→n∈U ∨ n+1∈U) ∧
              ∀ p∈P,∃ V⊆(highRow I Q p).filter (fun n=>p^t p∣n)\C,
                p^(Nat.log p M+1-t p)∣∑ n∈(U∩highRow I Q p)∪V,Nat.lcmUpto M/n)) := by
  classical
  filter_upwards [eventually_prime_count_quadratic,eventually_square_sieve_budget,eventually_gt_atTop (0:ℕ)] with r hπ hb hr
  have hcard:r≤(Nat.primesLE (r^2)).card:=by rwa [Nat.primesLE_card_eq_primeCounting]
  obtain ⟨P,hPsub,hPcard⟩:=Finset.exists_subset_card_eq hcard
  have hP:∀ p∈P,p.Prime ∧ p≤r^2:=fun p hp=>⟨Nat.prime_of_mem_primesLE (hPsub hp),Nat.le_of_mem_primesLE (hPsub hp)⟩
  have hPne:P.Nonempty:=Finset.card_pos.mp (by rw [hPcard];exact hr)
  refine ⟨P,hPcard,hP,?_⟩
  intro a M ha hwide hM
  dsimp only at hb
  let A:=4*r^3
  let K:=max ((64*A*r)^2) (16*A*2^r)
  have hA:∀ p∈P,4*p*P.card≤A:=by
    intro p hp
    rw [hPcard]
    dsimp [A]
    calc
      _≤4*r^2*r:=Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 (hP p hp).2)
      _=_:=by ring
  have hK:(64*A*P.card)^2≤K:=by rw [hPcard];exact le_max_left _ _
  have hKexp:16*A*2^P.card≤K:=by rw [hPcard];exact le_max_right _ _
  have hM':16*P.card*K*A≤M:=by rw [hPcard];exact hb.1.trans hM
  have hMs:K*K<M:=hb.2.trans_le hM
  -- obtain original cutoff and combine the nonsparse equivalence (no
  -- need to assume a candidate is already sparse).
  obtain ⟨h,hh⟩:=joint_sieved_cutoff_exists P M K A (fun p hp=>(hP p hp).1) hPne hA hK hM'
  obtain ⟨C,hC,t,hcb,hiff⟩:=high_small_core_theorem P h a M K ha hwide hMs
    (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1,(hh p hp).2.2.2.1⟩)
  have hbase:=joint_sieved_sparse_feasibility P h a M K A ha hwide hh hA hK hKexp hM'
  dsimp only at hbase hiff
  have hbound:(∑ p∈P,4*(p+2*P.card+1))≤4*r*(r^2+2*r+1):=by
    rw [hPcard]
    calc
      _≤∑ p∈P,4*(r^2+2*r+1):=Finset.sum_le_sum (fun p hp=>Nat.mul_le_mul_left _ (by have hh: p≤r^2:=(hP p hp).2;omega))
      _=_:=by simp [hPcard];ring
  have hcb':(C∪P.biUnion (fun p=>(highRow (Finset.Icc a M) (fun q=>q^h q) p).filter (fun n=>p^t p∣n))).card≤2*r*(r-1)+2+4*r*(r^2+2*r+1):=by
    apply hcb.trans
    rw [hPcard]
    rw [hPcard] at hbound
    exact Nat.add_le_add_left hbound _
  refine ⟨h,C,hC,t,hcb',?_⟩
  let H:=highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)
  have he:∀ p∈P,Nat.log p M-h p+1=Nat.log p M+1-h p:=by
    intro p hp;have h: h p≤Nat.log p M:=(hh p hp).2.2.1;omega
  constructor
  · rintro ⟨S,hS,hgap,hpass⟩
    obtain ⟨F,hF,haF,hMF,hsep,hpF⟩:=joint_high_test_necessary S (Finset.Icc a M) P M a h rfl ha hS hgap
      (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1⟩) hpass
    apply hiff.mp
    have hr:H\(H\F)=F:=by
      ext n
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hn;exact ⟨hF hn,fun h=>h.2 hn⟩
    refine ⟨H\F,Finset.sdiff_subset,by rw [hr];exact haF,by rw [hr];exact hMF,by rw [hr];exact hsep,?_⟩
    intro p hp
    rw [←he p hp]
    exact hpF p hp
  · intro hgood
    obtain ⟨S,hS,haS,hMS,hsep,hpass⟩:=hiff.mpr hgood
    have hr:H\(H\S)=S:=by
      ext n
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hn;exact ⟨hS hn,fun h=>h.2 hn⟩
    obtain ⟨U,hU,hgap,hpU,_⟩:=hbase.mpr ⟨H\S,Finset.sdiff_subset,haS,hMS,hsep,fun p hp=>by rw [hr,he p hp];exact hpass p hp⟩
    exact ⟨U,hU,hgap,hpU⟩
#print axioms eventually_square_sieve_budget
#print axioms eventually_growing_small_core
end Erdos287
