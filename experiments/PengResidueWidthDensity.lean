import PengNonzeroResidueWidth
open scoped BigOperators
namespace Erdos287
/-- At most r vertices may occupy each nonzero residue class,
so a compatible graph containing many labels must concentrate
in the unique zero class. This gives a multi-modulus pruning
criterion independent of the translation size. -/
theorem peng_zero_residue_width_lower (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H q r:ℕ) (hq:0<q) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤(A.filter (fun a=>q∣u+a)).card+(q-1)*min r (H/q+1) := by
  classical
  let f:=fun a:ℕ=>(u+a)%q
  have hf:∀ a∈A,f a∈Finset.range q:=by intro a ha;exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have heq:∑ c∈Finset.range q,(A.filter (fun a=>f a=c)).card=A.card:=by
    simpa using (Finset.sum_fiberwise_of_maps_to hf (fun _=> (1:ℕ)))
  have hsplit:Finset.range q=insert 0 (Finset.Ico 1 q):=by
    ext c
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]
    omega
  rw [hsplit,Finset.sum_insert (by simp)] at heq
  have hb:∑ c∈Finset.Ico 1 q,(A.filter (fun a=>f a=c)).card≤(q-1)*min r (H/q+1):=by
    calc
      _≤∑ c∈Finset.Ico 1 q,min r (H/q+1):=Finset.sum_le_sum (fun c hc=>
        peng_nonzero_residue_width A E u H q r hq hmax hdiv hsym hcap c
          (by have hh:=(Finset.mem_Ico.mp hc).1;omega))
      _=(q-1)*min r (H/q+1):=by simp [Nat.card_Ico]
  have hzero:A.filter (fun a=>f a=0)=A.filter (fun a=>q∣u+a):=by
    ext a
    simp [f,Nat.dvd_iff_mod_eq_zero]
  rw [hzero] at heq
  omega
#print axioms peng_zero_residue_width_lower
end Erdos287
