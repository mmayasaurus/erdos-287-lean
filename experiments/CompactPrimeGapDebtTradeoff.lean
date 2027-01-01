import CompactPrimeFactorProduct
import AnchorPrimeBands
import AlternatingDefects
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def unitDefectSites (S:Finset ℕ) (a M:ℕ):Finset ℕ :=
  (Finset.Ico a M).filter fun d=>d∈S∧d+1∈S

theorem gap_safe_opposite_zero_defect (S:Finset ℕ) (a M u v:ℕ)
    (hg:compactGapSafe S a M) (ha:a≤u) (hv:v≤M) (hu:u≤v)
    (hpar:(v-u)%2=1) (hno:u∉S∧v∉S):
    ∃ d∈unitDefectSites S a M,u≤d∧d<v := by
  classical
  let x:ℕ→ℕ:=fun n=>if n∈S then 1 else 0
  have hgap:∀ i, u ≤ i → i < v → 1 ≤ x i+x (i+1):=by
    intro i hi hj
    rcases hg.2.2 i (ha.trans hi) (hj.trans_le hv) with h|h
    · simp [x,h]
    · simp [x,h]
  obtain ⟨d,hd,hv',hbig⟩:=Erdos287.opposite_zeros_force_defect x u v hu hpar
    (by simp [x,hno.1]) (by simp [x,hno.2]) hgap
  have hh:d∈S∧d+1∈S:=by
    by_cases h:d∈S <;> by_cases h':d+1∈S <;> simp [x,h,h'] at hbig ⊢
  exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha.trans hd,hv'.trans_le hv⟩,hh⟩,hd,hv'⟩

/-- Opposite-parity short prime rows must either incur an actual
denominator factor or force a pair of consecutive retained sites. -/
theorem prime_pair_defect_or_debt (S:Finset ℕ) (a M p q:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hp3:3<p) (hq3:3<q)
    (hpM:M<2*p) (hqM:M<3*q)
    (ha:a≤p) (hord:p≤2*q) (hv:2*q≤M) (hpar:(2*q-p)%2=1)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M):
    (p∣(gridMass S).den∨q∣(gridMass S).den)∨
      ∃ d∈unitDefectSites S a M,p≤d∧d<2*q := by
  by_cases hpD:p∣(gridMass S).den
  · exact Or.inl (Or.inl hpD)
  by_cases hqD:q∣(gridMass S).den
  · exact Or.inl (Or.inr hqD)
  have hpdiv:M/p≤1:=by apply (Nat.div_le_iff_le_mul_add_pred hp.pos).2;omega
  have hqdiv:M/q≤2:=by apply (Nat.div_le_iff_le_mul_add_pred hq.pos).2;omega
  have hbp:poleBudget 1<p:=by
    have h:poleBudget 1=1:=by decide +kernel
    omega
  have hbq:poleBudget 2<q:=by
    have h:poleBudget 2=3:=by decide +kernel
    omega
  have hpNo:p∉S:=fun hn=>actual_prime_pole_target S M p 1 (gridMass S).den hp hpD hpdiv hbp hS dvd_rfl p hn dvd_rfl
  have hqNo:2*q∉S:=fun hn=>actual_prime_pole_target S M q 2 (gridMass S).den hq hqD hqdiv hbq hS dvd_rfl _ hn (dvd_mul_left _ _)
  exact Or.inr (gap_safe_opposite_zero_defect S a M p (2*q) hg ha hv hord hpar ⟨hpNo,hqNo⟩)

theorem prime_gap_debt_tradeoff {I:Type*} [DecidableEq I]
    (S:Finset ℕ) (a M:ℕ) (E:Finset I) (p q:I→ℕ)
    (hprime:∀ i∈E,(p i).Prime∧(q i).Prime)
    (hsep:∀ i∈E,∀ j∈E,i≠j→p i≠p j∧p i≠q j∧q i≠p j∧q i≠q j)
    (hdis:∀ i∈E,∀ j∈E,i≠j→2*q i≤p j∨2*q j≤p i)
    (hband:∀ i∈E,3<p i∧3<q i∧M<2*p i∧M<3*q i∧
        a≤p i∧p i≤2*q i∧2*q i≤M∧(2*q i-p i)%2=1)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M):
    ∃ C⊆E, E.card≤C.card+(unitDefectSites S a M).card ∧
      (∏ i∈C,min (p i) (q i))≤(gridMass S).den := by
  classical
  let C:=E.filter fun i=>p i∣(gridMass S).den∨q i∣(gridMass S).den
  have hC:C⊆E:=Finset.filter_subset _ _
  have hw:∀ i∈E\C,∃ d∈unitDefectSites S a M,p i≤d∧d<2*q i:=by
    intro i hi
    have h:=Finset.mem_sdiff.mp hi
    obtain ⟨hp,hq⟩:=hprime i h.1
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=hband i h.1
    have hh:=prime_pair_defect_or_debt S a M (p i) (q i) hp hq h1 h2 h3 h4 h5 h6 h7 h8 hS hg
    exact hh.resolve_left (fun h'=>h.2 (Finset.mem_filter.mpr ⟨h.1,h'⟩))
  let f:I→ℕ:=fun i=>if hi:i∈E\C then Classical.choose (hw i hi) else 0
  have hf:∀ i∈E\C,f i∈unitDefectSites S a M∧p i≤f i∧f i<2*q i:=by
    intro i hi
    simpa only [f,dite_eq_left hi] using Classical.choose_spec (hw i hi)
  have hinj:Set.InjOn f ↑(E\C):=by
    intro i hi j hj he
    by_contra hne
    have hi':i∈E\C:=hi
    have hj':j∈E\C:=hj
    have h1:=hf i hi'
    have h2:=hf j hj'
    rcases hdis i (Finset.mem_sdiff.mp hi').1 j (Finset.mem_sdiff.mp hj').1 hne with h|h <;> omega
  have hcard:(E\C).card≤(unitDefectSites S a M).card:=by
    rw [←Finset.card_image_iff.mpr hinj]
    exact Finset.card_le_card (by intro n hn;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn;exact (hf i hi).1)
  have he:=Finset.card_sdiff_add_card_eq_card hC
  refine ⟨C,hC,by omega,?_⟩
  exact disjoint_prime_disjunction_den_bound C p q (gridMass S).den (Rat.den_pos _)
    (fun i hi=>hprime i (hC hi)) (fun i hi j hj hn=>hsep i (hC hi) j (hC hj) hn)
    (fun i hi=>(Finset.mem_filter.mp hi).2)

#print axioms prime_pair_defect_or_debt
#print axioms prime_gap_debt_tradeoff
end Erdos287.CompactPole
