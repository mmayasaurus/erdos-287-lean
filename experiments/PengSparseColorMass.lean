import PengSparseEdgeLCM
open scoped BigOperators
namespace Erdos287
/-- A local capacity bound for each valuation color can replace
a single uniform independent-set budget. This keeps the
individual color losses available for weighted sieve experiments. -/
theorem peng_sparse_color_variable_budget (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H:ℕ) (r:ℕ→ℕ) (hu:0<u) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ c≤Nat.log 2 (u+H),∀ S⊆A,
      (∀ a∈S,(u+a).factorization 2=c)→
      (∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r c):
    A.card≤∑ c∈Finset.range (Nat.log 2 (u+H)+1),r c := by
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
  have hcolor:∀ c∈C,(A.filter (fun a=>f a=c)).card≤r c:=by
    intro c hc
    apply hcap c (by have hh:=Finset.mem_range.mp hc;omega) _ (Finset.filter_subset _ _)
    · exact fun a ha=>(Finset.mem_filter.mp ha).2
    · intro a ha b hb hne he
      obtain ⟨haA,haC⟩:=Finset.mem_filter.mp ha
      obtain ⟨hbA,hbC⟩:=Finset.mem_filter.mp hb
      have heq:(u+a).factorization 2=(u+b).factorization 2:=haC.trans hbC.symm
      rcases lt_or_gt_of_ne hne with hab|hba
      · exact peng_distinct_dyadic_levels (u+a) (u+b) (by omega) (by omega)
          (by rw [show u+b-(u+a)=b-a by omega];exact hdiv a haA b hbA hab he) heq
      · exact peng_distinct_dyadic_levels (u+b) (u+a) (by omega) (by omega)
          (by rw [show u+a-(u+b)=a-b by omega];exact hdiv b hbA a haA hba (hsym a haA b hbA he)) heq.symm
  have heq:∑ c∈C,(A.filter (fun a=>f a=c)).card=A.card:=by
    simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _=> (1:ℕ)))
  rw [←heq]
  exact Finset.sum_le_sum hcolor
#print axioms peng_sparse_color_variable_budget
end Erdos287
