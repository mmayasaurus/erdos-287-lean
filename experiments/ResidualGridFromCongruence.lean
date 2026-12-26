import ExactGridNearTarget
import JointHighMaskStart
open scoped BigOperators
namespace Erdos287

/-- Clearing any divisor of the common denominator leaves an
explicit residual lattice. -/
theorem residual_grid_from_cleared_sum (S:Finset ℕ) (M C D:ℕ)
    (hC:0<C) (hD:0<D) (hCD:C*D=Nat.lcmUpto M)
    (hS:∀ n∈S,0<n ∧ n≤M)
    (hpass:C∣∑ n∈S,Nat.lcmUpto M/n) :
    ∃ n:ℤ,(∑ d∈S,(1:ℚ)/d)=(n:ℚ)/D := by
  obtain ⟨k,hk⟩:=hpass
  have hD0:0<Nat.lcmUpto M:=Nat.lcmUpto_pos M
  have hsum:(∑ n∈S,(1:ℚ)/n)=((∑ n∈S,Nat.lcmUpto M/n:ℕ):ℚ)/(Nat.lcmUpto M:ℚ):=by
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0:= (hS n hn).1
    have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,(hS n hn).2⟩)
    have he:(↑(Nat.lcmUpto M/n):ℚ)*(n:ℚ)=(Nat.lcmUpto M:ℚ):=by exact_mod_cast Nat.div_mul_cancel hd
    field_simp
    linarith
  refine ⟨k,?_⟩
  rw [hsum,hk,←hCD]
  push_cast
  have hc:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
  have hd:(D:ℚ)≠0:=by exact_mod_cast hD.ne'
  field_simp
  <;> ring

theorem exact_if_residual_grid_small (S:Finset ℕ) (M C D a J:ℕ)
    (hC:0<C) (hD:0<D) (ha:0<a) (hCD:C*D=Nat.lcmUpto M)
    (hS:∀ n∈S,0<n ∧ n≤M)
    (hpass:C∣∑ n∈S,Nat.lcmUpto M/n)
    (herr:|(∑ d∈S,(1:ℚ)/d)-1|≤((J+1:ℕ):ℚ)/a)
    (hsmall:D*(J+1)<a) :
    ∑ d∈S,(1:ℚ)/d=1 := by
  by_contra! hne
  have h:=nonexact_target_grid_lower _ D a J hD ha (residual_grid_from_cleared_sum S M C D hC hD hCD hS hpass) herr hne
  omega
#print axioms residual_grid_from_cleared_sum
#print axioms exact_if_residual_grid_small
end Erdos287
