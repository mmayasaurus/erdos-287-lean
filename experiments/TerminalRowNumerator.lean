import TerminalParityBudget
import ActualParityForcedAnchors
import MaximalLayerDifference
open scoped BigOperators
namespace Erdos287

/-- The whole ordinary row numerator is divisible by p for any
terminal grid coprime to p, with no small-budget hypothesis. -/
theorem terminal_row_numerator (A J:Finset ℕ) (M p D K:ℕ)
    (hp:p.Prime) (hpM:p≤M) (hph:M<p*p)
    (hA:∀ n∈A,0<n∧n≤M) (hg:(gridMass A).den∣K)
    (hpK:¬p∣K) (hJ:ordinaryRowCofactors A p⊆J)
    (hdiv:∀ c∈J,c∣D) : p∣∑ c∈ordinaryRowCofactors A p,D/c:=by
  classical
  letI:Fact p.Prime:=⟨hp⟩
  let C:=Nat.lcmUpto M
  let N:=∑ n∈A,C/n
  have hC:0<C:=Nat.lcmUpto_pos M
  have hmass:gridMass A=(N:ℚ)/C:=by
    unfold gridMass N
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hd:n∣C:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))
    have he:((C/n:ℕ):ℚ)*(n:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel hd
    have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
    have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    linarith
  have hpC:p∣C:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.pos,hpM⟩)
  have hn:p∣N:=by
    by_contra h
    have hh:=prime_layer_survives (N:ℤ) C p 1 hC hp (by simpa using hpC) (by exact_mod_cast h)
    have hd:p∣(gridMass A).den:=by rw [hmass];simpa using hh
    exact hpK (hd.trans hg)
  have hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0:=Nat.dvd_iff_mod_eq_zero.mp hn
  exact actual_row_common_grid_pass A J M p D hpM hph hA hJ hdiv hpass
#print axioms terminal_row_numerator
end Erdos287
