import GlobalPairRepair
import ExactGridNearTarget
import ThresholdLCMDivisor
open scoped BigOperators
namespace Erdos287
/-- The repaired numerator's remaining LCM grid gives an exact
end-to-end bridge when all the mass uncertainty fits within a
single period. This includes the case when all digits are cleared. -/
theorem repaired_mass_exact_grid (S:Finset ℕ) (a M C K N:ℕ)
    (ha:0<a) (hCM:C≤M) (hS:S⊆Finset.Icc a M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto C∣∑ x∈S,Nat.lcmUpto M/x)
    (hm:|(∑ x∈S,(1:ℚ)/x)-1|≤(N:ℚ)*K/(a:ℚ)^2)
    (hsmall:N*K*Nat.lcmUpto C<a^2):
    ∑ x∈S,(1:ℚ)/x=1 := by
  let D:=Nat.lcmUpto C
  let b:=Nat.lcmUpto M/D
  have hD:0<D:=Nat.lcmUpto_pos C
  have hb:0<b:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) (Nat.lcmUpto_dvd_lcmUpto hCM)) hD
  have he:b*D=Nat.lcmUpto M:=Nat.div_mul_cancel (Nat.lcmUpto_dvd_lcmUpto hCM)
  obtain ⟨k,hk⟩:=hpass
  have hsum:(∑ x∈S,(1:ℚ)/x)=((∑ x∈S,Nat.lcmUpto M/x:ℕ):ℚ)/(Nat.lcmUpto M:ℚ):=by
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    have hx0:=ha.trans_le (Finset.mem_Icc.mp (hS hx)).1
    have hd:x∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hx0,(Finset.mem_Icc.mp (hS hx)).2⟩)
    have he:(↑(Nat.lcmUpto M/x):ℚ)*(x:ℚ)=(Nat.lcmUpto M:ℚ):=by exact_mod_cast Nat.div_mul_cancel hd
    apply (div_eq_div_iff (by exact_mod_cast hx0.ne') (by exact_mod_cast Nat.lcmUpto_ne_zero M)).2
    nlinarith only [he]
  have hgrid:∃ z:ℤ,(∑ x∈S,(1:ℚ)/x)=(z:ℚ)/D:=by
    refine ⟨k,?_⟩
    change (∑ x∈S,Nat.lcmUpto M/x)=b*k at hk
    rw [hsum,hk,←he]
    push_cast
    have hb0:(b:ℚ)≠0:=by exact_mod_cast hb.ne'
    have hD0:(D:ℚ)≠0:=by exact_mod_cast hD.ne'
    change (↑b* ↑k:ℚ)/(↑b* ↑D)=↑k/↑D
    field_simp
  apply near_integer_exact_grid _ D hD hgrid
  apply hm.trans_lt
  apply (div_lt_div_iff₀ (by positivity) (by exact_mod_cast hD : (0:ℚ)<D)).2
  rw [one_mul]
  dsimp [D]
  exact_mod_cast hsmall
#print axioms repaired_mass_exact_grid
end Erdos287
