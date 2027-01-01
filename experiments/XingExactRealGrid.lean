import XingCentralMinorJoin
open scoped BigOperators
namespace Erdos287

/-- On a common denominator grid, a matching residue implies exact
equality if the target and every possible subset sum lie in [0,1). -/
theorem xing_exact_real_grid (Q:ℕ) [NeZero Q] (S T:Finset ℕ) (r:ℕ)
    (hT:T⊆S) (hS:∀ n∈S,0<n∧n∣Q)
    (hsize:∑ n∈S,(1:ℚ)/n<1) (hr:r<Q)
    (hres:∑ n∈T,((Q/n:ℕ):ZMod Q)=(r:ZMod Q)):
    ∑ n∈T,(1:ℚ)/n=(r:ℚ)/Q := by
  have hQ:0<Q:=Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQq:(0:ℚ)<Q:=by exact_mod_cast hQ
  have hsum:∑ n∈T,(1:ℚ)/n<1:=
    (Finset.sum_le_sum_of_subset_of_nonneg hT (fun n _ _=>by positivity)).trans_lt hsize
  have he:((∑ n∈T,Q/n:ℕ):ℚ)=(Q:ℚ)*∑ n∈T,(1:ℚ)/n:=by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hp:=hS n (hT hn)
    have hnc:(0:ℚ)<n:=by exact_mod_cast hp.1
    have hnq:((Q/n:ℕ):ℚ)*(n:ℚ)=Q:=by exact_mod_cast Nat.div_mul_cancel hp.2
    rw [←mul_div_assoc,mul_one]
    exact (eq_div_iff hnc.ne').mpr hnq
  have hn:∑ n∈T,Q/n<Q:=by
    exact_mod_cast (show ((∑ n∈T,Q/n:ℕ):ℚ)<Q by rw [he];nlinarith [mul_lt_mul_of_pos_left hsum hQq])
  have hz:((∑ n∈T,Q/n:ℕ):ZMod Q)=(r:ZMod Q):=by push_cast;exact hres
  have hn':∑ n∈T,Q/n=r:=by
    have H:=congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt hn,ZMod.val_natCast_of_lt hr] at H
  rw [hn'] at he
  exact (eq_div_iff hQq.ne').mpr (by linarith [he])

#print axioms xing_exact_real_grid
end Erdos287
