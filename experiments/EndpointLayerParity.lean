import RowQuotientParity
open scoped BigOperators
namespace Erdos287

/-- If the top dyadic carrier is omitted, the second layer's
cardinality must be even for a fully passing mask. -/
theorem second_dyadic_layer_even (A:Finset ℕ) (M:ℕ)
    (he:2≤Nat.log 2 M) (hA:∀ n∈A,0<n ∧ n≤M)
    (hpass:2^Nat.log 2 M∣∑ n∈A,Nat.lcmUpto M/n) :
    ((A.filter (fun n=>n.factorization 2=Nat.log 2 M-1)).card)%2=0 := by
  let e:=Nat.log 2 M
  let D:=Nat.lcmUpto M
  have h2:2∣∑ n∈A,D/n:=dvd_trans (dvd_pow_self _ (by omega)) hpass
  have hM:0<M:=by
    by_contra! h
    have he0:M=0:=by omega
    subst M
    norm_num at he
  have ht:2^e∉A:=top_dyadic_carrier_omitted A M hM hA (Nat.dvd_iff_mod_eq_zero.mp h2)
  have hnot(n:ℕ)(hn:n∈A):n.factorization 2<e:=by
    by_contra! h
    exact ht (even_top_unique M n (hA n hn) h ▸ hn)
  have hD2:2∣D:=(dvd_trans (show 2∣2^e from dvd_pow_self _ (by omega)) (by
    letI:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
    exact (power_layer_lcm_unit M 2).1))
  let D':=D/2
  have hDpos:0<D':=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hD2) (by decide)
  have hDfact:D'.factorization 2=e-1:=by
    have hh:=congrArg (fun k:ℕ=>k.factorization 2) (Nat.div_mul_cancel hD2)
    change (D'*2).factorization 2=D.factorization 2 at hh
    rw [Nat.factorization_mul hDpos.ne' (by decide),Finsupp.add_apply,Nat.factorization_lcmUpto M Nat.prime_two,Nat.prime_two.factorization_self] at hh
    omega
  have hdiv(n:ℕ)(hn:n∈A):n∣D':=by
    have hval:=actual_dyadic_weight_factorization M n (hA n hn)
    change (D/n).factorization 2+n.factorization 2=e at hval
    have hW:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) (Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn)))) (hA n hn).1
    have hw:2∣D/n:=(Nat.prime_two.dvd_iff_one_le_factorization hW.ne').mpr (by have :=hnot n hn;omega)
    obtain ⟨z,hz⟩:=hw
    use z
    have he:D=(D/n)*n:=(Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn)))).symm
    rw [hz] at he
    dsimp [D']
    rw [he,show 2*z*n=n*z*2 by ring,Nat.mul_div_cancel _ (by decide)]
  have hw(n:ℕ)(hn:n∈A):D/n=2*(D'/n):=by
    apply Nat.eq_of_mul_eq_mul_right (hA n hn).1
    have hnD:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))
    rw [Nat.div_mul_cancel hnD,Nat.mul_assoc,Nat.div_mul_cancel (hdiv n hn)]
    simpa [D',Nat.mul_comm] using (Nat.div_mul_cancel hD2).symm
  have hs:∑ n∈A,D/n=2*(∑ n∈A,D'/n):=by rw [Finset.mul_sum];exact Finset.sum_congr rfl hw
  have h4:4∣∑ n∈A,D/n:=dvd_trans (show 4∣2^e from pow_dvd_pow 2 he) hpass
  rw [hs] at h4
  have hp:2∣∑ n∈A,D'/n:= (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp (by simpa using h4 : 2*2∣2*(∑ n∈A,D'/n))
  have hh:=cleared_grid_parity D' A hDpos (fun n hn=>⟨(hA n hn).1,hdiv n hn⟩)
  rw [hDfact,Nat.dvd_iff_mod_eq_zero.mp hp] at hh
  exact hh.symm

#print axioms second_dyadic_layer_even
end Erdos287
