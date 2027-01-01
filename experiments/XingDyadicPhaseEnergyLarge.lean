import XingEnergyMultiplicityScale
import XingEnergyPowerSavingLarge
import XingFullCarrierPool
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Explicit dyadic benchmark: high frequencies have growing energy despite
arbitrary deletion of up to M^(2/3) carriers. This is not yet the full
weighted Fourier estimate for arbitrary interval ratios or low frequencies. -/
theorem xing_dyadic_phase_energy_large (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,
      2^(3*h-3*h/32)≤((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
        fun n=>0<n∧n∣xingOddLCM (2^y)).card ∧
      ∀ B:Finset ℕ,∀ f:ℤ,
      B.card≤2^(5*h/2) →
      (2:ℤ)^(2*h)<2*f →
      2*f+(2:ℤ)^(2*h)<2*(xingOddLCM (2^y):ℤ) →
      (2:ℚ)^(h/2)≤
        ∑ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y))\B,
          ((2:ℚ)*(xingDist f n).toNat/n)^2 := by
  obtain ⟨N,hN⟩:=xing_global_energy_actual 32 2 2 (by decide)
  filter_upwards [xing_energy_scale_parameters_full,xing_full_carrier_pool 32 (by decide),xing_energy_multiplicity_scale ((k+1)^(k*2^k)) k hk,
    eventually_ge_atTop (max 32 (2*N+32):ℕ)] with h hscale hpool hmult hh
  obtain ⟨y,w,hy,hw,hwl,ht,hbase,hfull⟩:=hscale
  refine ⟨y,hy,hpool y hfull,?_⟩
  intro B f hB hf hQ
  let H:ℕ:=2^h
  let Z:ℕ:=2^(2*h)
  let X:ℕ:=3*2^(2*h-2)
  let M:ℕ:=2^(3*h)
  let L:ℕ:=2^(3*h-1)
  have h32:32≤h:=le_trans (le_max_left ..) hh
  have hN1:N≤2*h:=by omega
  have hN2:N≤h-y:=by omega
  have hZ:Z=4*2^(2*h-2):=by
    dsimp [Z]
    conv_lhs => rw [show 2*h=2*h-2+2 by omega,pow_add]
    norm_num
    ring
  have hMH:Z*H=M:=by dsimp [Z,H,M];rw [←pow_add];congr 1;omega
  have hLM:M=2*L:=by
    dsimp [M,L]
    conv_lhs => rw [show 3*h=3*h-1+1 by omega,pow_add,pow_one]
    ring
  have hX0:0<X:=by dsimp [X];positivity
  have hXZ:X≤Z:=by dsimp [X];omega
  have hwidth:Z≤2^2*(Z-X):=by dsimp [X] at *;norm_num;omega
  have hL0:0<L:=by dsimp [L];positivity
  have h4:4*2^2≤2^(h-y):=by
    norm_num
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤h-y by omega)
  have hC:2^2*L≤(2^2-1)*(X*H):=by
    norm_num
    have hx:X*H=3*(2^(2*h-2)*H):=by dsimp [X];ring
    rw [hZ,mul_assoc] at hMH
    omega
  have hLX:L≤X*H:=by norm_num at hC;omega
  have hf' :(Z:ℤ)<2*f:=by simpa [Z] using hf
  have hQ':2*f+(Z:ℤ)<2*(xingOddLCM (2^y):ℤ):=by simpa [Z] using hQ
  have hcount:=hN (2*h) h y w y (2^y) X Z L M H (2^(h/16)) k B f
    hN1 hN2 (by omega) le_rfl
    (Nat.pow_lt_pow_right (by decide) (by omega)) hw hwl ht le_rfl (by positivity)
    le_rfl hL0 h4 (by omega) hmult hX0 hXZ le_rfl
    (Nat.pow_lt_pow_right (by decide) (by omega)) hwidth
    (Nat.pow_le_pow_right (by decide) hbase) hLX hMH.le hC hf' hQ'
  dsimp [H,Z,X,L,M] at hcount
  push_cast at hcount
  rw [←pow_mul] at hcount
  rw [show h*2=2*h by omega] at hcount
  exact xing_energy_power_saving_large h y B.card _ h32 hy hB hcount

#print axioms xing_dyadic_phase_energy_large
end Erdos287
