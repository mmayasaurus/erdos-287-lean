import UniformPhysicalScale
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 1000000
/-- Choose depth once for any fixed positive lower layer exponent.
The exact finite Fourier, physical-width and power-buffer conditions
then follow from a fixed polynomial gap from the top layer. -/
theorem eventual_uniform_physical_scale_margin (d e E:ℕ) (hd:0<d) (he:0<e):
    ∃ R:ℕ,2≤R∧
    ∀ᶠ n:ℕ in atTop,∀ M Q:ℕ,2^n≤M→M≤2^(d*n)→2^(e*n)≤Q→
      Q*n^(E+7)≤M→
      let N:=d*n+2
      let W:=N^5
      0<W∧2*W≤Q∧Real.log (2*(Q:ℝ))≤N∧
      20*(Nat.log 2 M)^E≤M/(Q*W)∧100≤M/(Q*W)∧
      2^(R*(4*R*R))*M*(2*W)^(R-1)<Q^(R+1) := by
  obtain ⟨R,hR,hRde⟩:=root_depth_for_layer d e he
  refine ⟨R,hR,?_⟩
  have hmargin:=eventual_general_layer_margin R d e 6 (2^(R*(4*R*R))) 1 (by omega) hRde (by positivity)
  filter_upwards [eventual_uniform_physical_scale d e E hd he,hmargin,eventually_ge_atTop (2*(d+2)^5:ℕ)] with n hn hm hN
  intro M Q hMlo hMhi hQlo htop N W
  have hconditions:=hn M Q hMlo hMhi hQlo htop
  have hpos:0<(d+2)^5:=by positivity
  have hn1:1≤n:=by omega
  have hW:2*W≤n^6:=by
    have hN':N≤(d+2)*n:=by dsimp [N];nlinarith
    have hw:W≤((d+2)*n)^5:=Nat.pow_le_pow_left hN' _
    calc
      _≤2*((d+2)*n)^5:=Nat.mul_le_mul_left _ hw
      _=(2*(d+2)^5)*n^5:=by rw [mul_pow];ring
      _≤n*n^5:=Nat.mul_le_mul_right _ hN
      _=_:=by ring
  exact ⟨hconditions.1,hconditions.2.1,hconditions.2.2.1,hconditions.2.2.2.1,hconditions.2.2.2.2,by simpa using hm M Q (2*W) hMhi hQlo hW⟩

#print axioms eventual_uniform_physical_scale_margin
end Erdos287
