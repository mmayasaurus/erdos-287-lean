import PengGcdLcmDistribute
namespace Erdos287
theorem peng_gcd_finset_lcm_generic {ι:Type*} [DecidableEq ι] (E:Finset ι) (d:ι→ℕ) (c:ℕ)
    (hc:0<c) (hD:∀ i∈E,0<d i):
    Nat.gcd (E.lcm d) c=E.lcm (fun i=>Nat.gcd (d i) c) := by
  induction E using Finset.induction_on with
  | empty=>simp
  | @insert i E hi ih=>
    have hd:0<d i:=hD i (Finset.mem_insert_self _ _)
    have he:∀ j∈E,0<d j:=fun j hj=>hD j (Finset.mem_insert_of_mem hj)
    have hL:0<E.lcm d:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj=>(he j hj).ne'))
    rw [Finset.lcm_insert,Finset.lcm_insert]
    change Nat.gcd (Nat.lcm (d i) (E.lcm d)) c=Nat.lcm (Nat.gcd (d i) c) (E.lcm (fun j=>Nat.gcd (d j) c))
    rw [peng_gcd_lcm_distribute _ _ _ hd hL hc,ih he]
#print axioms peng_gcd_finset_lcm_generic
end Erdos287
