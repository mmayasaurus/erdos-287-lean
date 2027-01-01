import PengEdgeSystemCRT
import Mathlib.Data.Nat.Factorization.Basic
namespace Erdos287
/-- GCD distributes over the LCM for nonzero natural moduli.
This permits an exact compatibility test for a merged CRT row. -/
theorem peng_gcd_lcm_distribute (a b c:ℕ) (ha:0<a) (hb:0<b) (hc:0<c):
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have hl:=Nat.lcm_ne_zero ha.ne' hb.ne'
  have hag:Nat.gcd a c≠0:=fun h=>ha.ne' (Nat.gcd_eq_zero_iff.mp h).1
  have hbg:Nat.gcd b c≠0:=fun h=>hb.ne' (Nat.gcd_eq_zero_iff.mp h).1
  apply Nat.factorization_inj
  · exact fun h=>hc.ne' (Nat.gcd_eq_zero_iff.mp h).2
  · exact Nat.lcm_ne_zero hag hbg
  rw [Nat.factorization_gcd hl hc.ne',Nat.factorization_lcm hag hbg,
      Nat.factorization_lcm ha.ne' hb.ne',Nat.factorization_gcd ha.ne' hc.ne',
      Nat.factorization_gcd hb.ne' hc.ne']
  ext p
  change min (max (a.factorization p) (b.factorization p)) (c.factorization p) =
    max (min (a.factorization p) (c.factorization p)) (min (b.factorization p) (c.factorization p))
  omega

theorem peng_gcd_finset_lcm (E:Finset ℕ) (d:ℕ→ℕ) (c:ℕ)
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
#print axioms peng_gcd_lcm_distribute
#print axioms peng_gcd_finset_lcm
end Erdos287
