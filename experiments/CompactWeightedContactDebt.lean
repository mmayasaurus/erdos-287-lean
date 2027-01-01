import CompactContactIncidenceDebt
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A bounded occupation score with positive surplus above the
failure threshold gives a quantitative lower bound on good weight. -/
theorem weighted_good_fraction {I:Type*} [DecidableEq I]
    (C:Finset I) (w y:I→ℝ) (b k:ℝ)
    (hw:∀ i∈C,0≤w i) (hy:∀ i∈C,y i≤k) :
    (∑ i∈C,w i*y i)-b*(∑ i∈C,w i)≤
      (k-b)*(∑ i∈C.filter (fun i=>b<y i),w i) := by
  classical
  let G:=C.filter fun i=>b<y i
  let F:=C.filter fun i=>¬b<y i
  have hsplit:=Finset.sum_filter_add_sum_filter_not C (fun i=>b<y i) (fun i=>w i*(y i-b))
  have hg:(∑ i∈G,w i*(y i-b))≤∑ i∈G,w i*(k-b):=by
    apply Finset.sum_le_sum
    intro i hi
    have hiC: i∈C:=(Finset.mem_filter.mp hi).1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hy i hiC) b) (hw i hiC)
  have hf:(∑ i∈F,w i*(y i-b))≤0:=by
    apply Finset.sum_nonpos
    intro i hi
    have hh:=Finset.mem_filter.mp hi
    exact mul_nonpos_of_nonneg_of_nonpos (hw i hh.1) (sub_nonpos.mpr (le_of_not_gt hh.2))
  rw [←Finset.sum_mul] at hg
  have he:(∑ i∈C,w i*(y i-b))=(∑ i∈C,w i*y i)-b*(∑ i∈C,w i):=by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    ring
  change (∑ i∈G,w i*(y i-b))+(∑ i∈F,w i*(y i-b))=_ at hsplit
  rw [he] at hsplit
  change (∑ i∈C,w i*y i)-b*(∑ i∈C,w i)≤(k-b)*(∑ i∈G,w i)
  linarith [hg,hf]

/-- The exact arithmetic transfer from a lower weighted contact
sum bounded by a pointwise envelope to the number of denominator
prime factors. -/
theorem weighted_incidence_debt {I:Type*} [DecidableEq I]
    (S:Finset ℕ) (a M:ℕ) (C:Finset I) (p q x:I→ℕ)
    (K L:ℕ) (w:I→ℝ) (W:ℝ)
    (hL:0<L) (hW:0≤W) (hw:∀ i∈C,w i≤W)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hcontact:∀ i∈C,(p i).Prime∧(q i).Prime∧
      L≤p i∧L≤q i∧poleBudget (M/p i)<p i∧poleBudget (M/q i)<q i∧
      a≤x i∧x i<M∧p i∣x i∧q i∣x i+1)
    (hp:∀ r:ℕ,(C.filter (fun i=>p i=r)).card≤K)
    (hq:∀ r:ℕ,(C.filter (fun i=>q i=r)).card≤K):
    ∃ E:Finset ℕ,(∀ r∈E,r.Prime∧L≤r∧r∣(gridMass S).den)∧
      (∑ i∈C,w i)≤((2*K*E.card:ℕ):ℝ)*W∧L^E.card≤(gridMass S).den := by
  obtain ⟨E,hE,hc,hd⟩:=actual_contact_incidence_debt S a M C p q x K L hL hS hg hcontact hp hq
  refine ⟨E,hE,?_,hd⟩
  calc
    _≤∑ i∈C,W:=Finset.sum_le_sum hw
    _=(C.card:ℝ)*W:=by simp
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hW

#print axioms weighted_good_fraction
#print axioms weighted_incidence_debt
end Erdos287.CompactPole
namespace Erdos287.CompactPole
open scoped BigOperators
theorem weighted_second_moment_debt {I:Type*} [DecidableEq I]
    (S:Finset ℕ) (a M:ℕ) (C:Finset I) (p q x:I→ℕ)
    (K L:ℕ) (w:I→ℝ) (V:ℝ)
    (hL:0<L) (hV:0≤V) (hv:∑ i∈C,(w i)^2≤V)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hcontact:∀ i∈C,(p i).Prime∧(q i).Prime∧
      L≤p i∧L≤q i∧poleBudget (M/p i)<p i∧poleBudget (M/q i)<q i∧
      a≤x i∧x i<M∧p i∣x i∧q i∣x i+1)
    (hp:∀ r:ℕ,(C.filter (fun i=>p i=r)).card≤K)
    (hq:∀ r:ℕ,(C.filter (fun i=>q i=r)).card≤K):
    ∃ E:Finset ℕ,(∀ r∈E,r.Prime∧L≤r∧r∣(gridMass S).den)∧
      (∑ i∈C,w i)^2≤((2*K*E.card:ℕ):ℝ)*V∧L^E.card≤(gridMass S).den := by
  obtain ⟨E,hE,hc,hd⟩:=actual_contact_incidence_debt S a M C p q x K L hL hS hg hcontact hp hq
  refine ⟨E,hE,?_,hd⟩
  have h: (∑ i∈C,w i)^2≤(C.card:ℝ)*(∑ i∈C,(w i)^2):=by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq C (fun _=> (1:ℝ)) w
  exact h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hV))
#print axioms weighted_second_moment_debt
end Erdos287.CompactPole
