import JointProtectedIntegerBudget
import SievedMassTarget
open scoped BigOperators
namespace Erdos287

theorem protected_digit_count_le (P:Finset ℕ) (h:ℕ→ℕ) (M:ℕ)
    (hp:∀ p∈P,p.Prime ∧ h p≤Nat.log p M) :
    (∑ p∈P,(h p-1))≤P.card*Nat.log 2 M := by
  calc
    _≤∑ p∈P,Nat.log 2 M:=Finset.sum_le_sum (fun p hpP=>
      (Nat.sub_le _ _).trans ((hp p hpP).2.trans (Nat.log_anti_left (by decide) (hp p hpP).1.two_le)))
    _=_:=by simp

theorem protected_budget_from_cutoff (P:Finset ℕ) (h:ℕ→ℕ) (a M K A:ℕ)
    (hwide:2*a<M) (hA:0<A)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hC:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M)
    (hJ:32*A*(2*P.card+2*(P.card*Nat.log 2 M)+1)≤K) :
    ∀ p∈P,∀ (j:ℕ),(0<j)→(j<h p)→
      ∃ X:ℕ,a+p^j*p*X<M ∧
      ((2*(∑ q∈P,(h q-1))+1+∑ q∈P.erase p,2*(M/(p^j*q^h q)+1):ℕ):ℚ)
        ≤(X:ℚ)/((P.erase p).card+1:ℕ)-(2:ℚ)^(P.erase p).card := by
  classical
  intro p hpP j hj hjh
  have hr:0<P.card:=Finset.card_pos.mpr ⟨p,hpP⟩
  have hd:0<p^j:=pow_pos (hp p hpP).1.pos _
  have hx:((K:ℕ):ℝ)<(M:ℝ)/(p^j:ℕ):=by
    apply (lt_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<(p^j:ℕ))).2
    exact_mod_cast (hp p hpP).2.2.2.2 j hjh
  have hpc:(P.erase p).card+1≤P.card:=by rw [Finset.card_erase_of_mem hpP];omega
  have hg:32*A*(2*P.card+2*(∑ q∈P,(h q-1))+1)≤K:=by
    apply le_trans _ hJ
    apply Nat.mul_le_mul_left
    have hh:=protected_digit_count_le P h M (fun q hq=>⟨(hp q hq).1,(hp q hq).2.2.1⟩)
    omega
  obtain ⟨B,X,_,hwide',hb,hb'⟩:=joint_protected_integer_budget M a (p^j) A P.card K p hd hA hr hwide
    (hp p hpP).1.pos (hC p hpP) hK hKexp hMK hx (P.erase p) (fun q=>q^h q) hpc
    (fun q hq=>⟨pow_pos (hp q (Finset.mem_erase.mp hq).2).1.pos _,(hp q (Finset.mem_erase.mp hq).2).2.2.2.1⟩)
    (∑ q∈P,(h q-1)) hg
  refine ⟨X,hwide',le_trans ?_ hb'⟩
  exact_mod_cast (show 2*(∑ q∈P,(h q-1))+1+∑ q∈P.erase p,2*(M/(p^j*q^h q)+1)≤B by omega)
#print axioms protected_digit_count_le
#print axioms protected_budget_from_cutoff
end Erdos287
