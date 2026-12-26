import IndexedPrimeSaturation
import HighRowsDisjoint
open scoped BigOperators
namespace Erdos287

/-- A populated exact valuation layer permits any next digit.
The choice is a subset of actual sites, with repeated residues
allowed. It changes neither higher digits nor other rows. -/
theorem saturated_valuation_digit (M p j N:ℕ) (J:Finset ℕ)
    (hp:p.Prime) (hj:1≤j) (hje:j≤Nat.log p M)
    (hJ:∀ n∈J,0<n ∧ n≤M ∧ n.factorization p=j)
    (hc:p≤J.card+1) (hN:p^(Nat.log p M-j)∣N) :
    ∃ S⊆J,p^(Nat.log p M-j+1)∣N+∑ n∈S,Nat.lcmUpto M/n := by
  classical
  letI:Fact p.Prime:=⟨hp⟩
  let D:=Nat.lcmUpto M
  let e:=Nat.log p M
  let k:=e-j
  let w:=fun n:ℕ=>D/n/p^k
  have hd (n:ℕ) (hn:n∈J):p^k∣D/n ∧ ¬p∣w n:=by
    obtain ⟨hn0,hnM,hnv⟩:=hJ n hn
    have hnd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,hnM⟩)
    have hD:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hnd) hn0
    have hv:=actual_prime_weight_factorization M p n hp ⟨hn0,hnM⟩
    change (D/n).factorization p+n.factorization p=e at hv
    have he:(D/n).factorization p=k:=by dsimp [k];omega
    have hdiv:p^k∣D/n:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
    refine ⟨hdiv,?_⟩
    intro hh
    have hh':p^(k+1)∣D/n:=by
      rw [pow_succ,←Nat.div_mul_cancel hdiv]
      simpa [w,Nat.mul_comm] using Nat.mul_dvd_mul_left (p^k) hh
    have hbad: k+1≤(D/n).factorization p:=(hp.pow_dvd_iff_le_factorization hD.ne').mp hh'
    omega
  have hw:∀ n∈J,(w n:ZMod p)≠0:=by
    intro n hn h
    have hh:=ZMod.natCast_eq_zero_iff (w n) p
    exact (hd n hn).2 (hh.mp h)
  obtain ⟨x,hx⟩:=hN
  obtain ⟨S,hS,hs⟩:=indexed_residue_full p hp J (fun n=>(w n:ZMod p)) hw hc (-(x:ZMod p))
  have he:(∑ n∈S,D/n)=p^k*(∑ n∈S,w n):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact (Nat.mul_div_cancel' (hd n (hS hn)).1).symm
  have hh:((x+∑ n∈S,w n:ℕ):ZMod p)=0:=by push_cast; rw [hs,add_neg_cancel]
  have hdvd:p∣x+∑ n∈S,w n:=(ZMod.natCast_eq_zero_iff _ _).mp hh
  obtain ⟨y,hy⟩:=hdvd
  refine ⟨S,hS,?_⟩
  change p^(k+1)∣N+∑ n∈S,D/n
  rw [he,hx,←mul_add,hy,pow_succ]
  change p^k*p∣p^k*(p*y)
  rw [←mul_assoc]
  exact dvd_mul_right _ _
#print axioms saturated_valuation_digit
end Erdos287
