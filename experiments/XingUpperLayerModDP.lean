import XingRowPowerSubsets
import XingOddComplementValuation
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- For any precision r below the required quotient exponent, only
the upper r layers of that prime can contribute modulo p^r.
All other sites have zero weight, so the exact DP can omit them. -/
theorem xing_upper_layer_weight_zero (M p r n:ℕ)
    (hp:p.Prime) (hr:r≤Nat.log p M) (hn:0<n) (hnM:n≤M)
    (hsmall:¬p^(Nat.log p M-r+1)∣n):
    p^r∣Nat.lcmUpto M/n := by
  have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn,hnM⟩)
  have hw:0<Nat.lcmUpto M/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn
  have hval:=congrArg (fun x:ℕ=>x.factorization p) (Nat.div_mul_cancel hd)
  rw [Nat.factorization_mul hw.ne' hn.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp] at hval
  have hnval:n.factorization p≤Nat.log p M-r:=by
    by_contra! h
    exact hsmall ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
  exact (hp.pow_dvd_iff_le_factorization hw.ne').mpr (by omega)

theorem xing_upper_layer_sum_div (A:Finset ℕ) (Y M p r:ℕ)
    (hp:p.Prime) (hY0:0<Y) (hY:Y≤M)
    (hr:r≤(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y))
    (hA:∀ n∈A,0<n∧n≤M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    p^r∣∑ n∈A.filter (fun n=>p^(Nat.log p M-r+1)∣n),Nat.lcmUpto M/n := by
  let Q:=p^(Nat.log p M-r+1)
  let S:=A.filter fun n=>Q∣n
  have hR:r≤Nat.log p M:=by split at hr <;> omega
  have hrow: p^r∣∑ n∈A,Nat.lcmUpto M/n:=
    (pow_dvd_pow p hr).trans ((xing_quotient_pass_iff_rows Y M _ hY hY0).mp hpass p hp)
  have hlow:p^r∣∑ n∈A\S,Nat.lcmUpto M/n:=by
    apply Finset.dvd_sum
    intro n hn
    have hnA: n∈A:=(Finset.mem_sdiff.mp hn).1
    have hnot:¬Q∣n:=fun h=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hnA,h⟩)
    exact xing_upper_layer_weight_zero M p r n hp hR (hA n hnA).1 (hA n hnA).2 hnot
  have hsplit:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto M/n) (show S⊆A from Finset.filter_subset _ _)
  have hdiv:p^r∣(∑ n∈A\S,Nat.lcmUpto M/n)+(∑ n∈S,Nat.lcmUpto M/n):=hsplit.symm ▸ hrow
  exact (Nat.dvd_add_iff_left hlow).mpr (by simpa [Nat.add_comm] using hdiv)

#print axioms xing_upper_layer_weight_zero
#print axioms xing_upper_layer_sum_div
end
end Erdos287
