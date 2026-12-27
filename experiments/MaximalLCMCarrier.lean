import CofactorGridSaturated
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace Erdos287

theorem prime_power_lcm_carrier (J:Finset ℕ) (q e:ℕ) (hq:q.Prime) (he0:0<e)
    (hpos:∀ j∈J,0<j) (he:q^e∣J.lcm id) :
    ∃ j∈J,q^e∣j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp at he
    rcases he with h|h
    · exact False.elim (hq.ne_one h)
    · omega
  | @insert j J hj ih =>
    have hj0:0<j:=hpos j (Finset.mem_insert_self _ _)
    have hJpos:∀ x∈J,0<x:=fun x hx=>hpos x (Finset.mem_insert_of_mem hx)
    have hC:0<J.lcm id:=by
      apply Nat.pos_of_ne_zero
      simp only [ne_eq,Finset.lcm_eq_zero_iff]
      push_neg
      exact fun n hn=>(hJpos n hn).ne'
    rw [Finset.lcm_insert] at he
    change q^e∣Nat.lcm j (J.lcm id) at he
    have hn:0<Nat.lcm j (J.lcm id):=Nat.lcm_pos hj0 hC
    have hfac: e≤(Nat.lcm j (J.lcm id)).factorization q:=(hq.pow_dvd_iff_le_factorization hn.ne').mp he
    rw [Nat.factorization_lcm hj0.ne' hC.ne'] at hfac
    change e≤max (j.factorization q) ((J.lcm id).factorization q) at hfac
    rcases le_max_iff.mp hfac with h|h
    · exact ⟨j,Finset.mem_insert_self _ _,(hq.pow_dvd_iff_le_factorization hj0.ne').mpr h⟩
    · obtain ⟨x,hx,hd⟩:=ih hJpos ((hq.pow_dvd_iff_le_factorization hC.ne').mpr h)
      exact ⟨x,Finset.mem_insert_of_mem hx,hd⟩

theorem maximal_lcm_cleared_unit (J:Finset ℕ) (q e:ℕ) (hq:q.Prime)
    (hpos:∀ j∈J,0<j) (he:q^e∣J.lcm id) (hmax:¬q^(e+1)∣J.lcm id) (he0:0<e):
    ∃ j∈J, q^e∣j ∧ ¬q∣(J.lcm id)/j := by
  obtain ⟨j,hj,hjd⟩:=prime_power_lcm_carrier J q e hq he0 hpos he
  refine ⟨j,hj,hjd,?_⟩
  intro h
  have hd:j∣J.lcm id:=Finset.dvd_lcm hj
  have hh:q^(e+1)∣J.lcm id:=by
    rw [pow_succ]
    have h1:q^e*q∣j*((J.lcm id)/j):=Nat.mul_dvd_mul hjd h
    simpa [Nat.mul_div_cancel' hd] using h1
  exact hmax hh

theorem noncarrier_cleared_divisible (J:Finset ℕ) (q e j:ℕ) (hq:q.Prime)
    (hpos:∀ j∈J,0<j) (he:q^e∣J.lcm id) (hj:j∈J) (hn:¬q^e∣j):
    q∣(J.lcm id)/j := by
  let C:=J.lcm id
  have hC:0<C:=by
    apply Nat.pos_of_ne_zero
    unfold C
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun n hn=>(hpos n hn).ne'
  have hjd:j∣C:=Finset.dvd_lcm hj
  have hmul:j*(C/j)=C:=Nat.mul_div_cancel' hjd
  have hd0:0<C/j:=by
    by_contra h
    have hz:C/j=0:=Nat.eq_zero_of_not_pos h
    rw [hz,mul_zero] at hmul
    exact hC.ne' hmul.symm
  by_contra hd
  have hfac:(C/j).factorization q=0:=Nat.factorization_eq_zero_of_not_dvd hd
  have hEq:C.factorization q=j.factorization q:=by
    rw [←hmul,Nat.factorization_mul (hpos j hj).ne' hd0.ne']
    simp [hfac]
  have heq: e≤C.factorization q:=(hq.pow_dvd_iff_le_factorization hC.ne').mp he
  apply hn
  exact (hq.pow_dvd_iff_le_factorization (hpos j hj).ne').mpr (by rwa [←hEq])

#print axioms prime_power_lcm_carrier
#print axioms maximal_lcm_cleared_unit
#print axioms noncarrier_cleared_divisible
end Erdos287
