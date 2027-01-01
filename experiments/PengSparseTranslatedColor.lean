import PengSparseColorBudget
import PengTranslatedColorBudget
open scoped BigOperators
namespace Erdos287
/-- For a sparse graph only the independence capacity is needed.
The number of dyadic valuation colors allowed by translated
height bounds the number of vertices without assuming a clique. -/
theorem peng_sparse_translated_color_bound (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r:ℕ) (hu:0<u) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤r*(Nat.log 2 (u+H)+1) := by
  classical
  let f:=fun a:ℕ=>(u+a).factorization 2
  let C:=Finset.range (Nat.log 2 (u+H)+1)
  have hf:∀ a∈A,f a∈C:=by
    intro a ha
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    exact (Nat.le_of_dvd (by omega : 0<u+a)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+a≠0)).mpr le_rfl)).trans
      (Nat.add_le_add_left (hmax a ha) u)
  have hcolor:∀ c∈C,(A.filter (fun a=>f a=c)).card≤r:=by
    intro c hc
    apply hcap _ (Finset.filter_subset _ _)
    intro a ha b hb hne he
    obtain ⟨haA,haC⟩:=Finset.mem_filter.mp ha
    obtain ⟨hbA,hbC⟩:=Finset.mem_filter.mp hb
    have heq:(u+a).factorization 2=(u+b).factorization 2:=haC.trans hbC.symm
    rcases lt_or_gt_of_ne hne with hab|hba
    · exact peng_distinct_dyadic_levels (u+a) (u+b) (by omega) (by omega)
        (by rw [show u+b-(u+a)=b-a by omega];exact hdiv a haA b hbA hab he) heq
    · exact peng_distinct_dyadic_levels (u+b) (u+a) (by omega) (by omega)
        (by rw [show u+a-(u+b)=a-b by omega];exact hdiv b hbA a haA hba (hsym a haA b hbA he)) heq.symm
  have heq:∑ c∈C,(A.filter (fun a=>f a=c)).card=A.card:=by
    have hi:A.image f⊆C:=by
      intro c hc
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
      exact hf a ha
    simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _=> (1:ℕ)))
  rw [←heq]
  exact (Finset.sum_le_sum hcolor).trans_eq (by simp [C,mul_comm])
#print axioms peng_sparse_translated_color_bound
end Erdos287
