import XingProtectedDyadicEnergy
import XingProtectedLowFrequency
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- Combined energy for the protected pool, excluding the central
frequency band as before. At most a polynomial-in-log contact bound
is needed, and all short ordinary-prime neighbors are excluded. -/
theorem xing_protected_combined_energy (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      2^(3*h-3*h/32)≤((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q).card ∧
      ∀ B:Finset ℕ,∀ f:ℤ,B.card≤2^(5*h/2)→(2:ℤ)^(7*h/4)≤f→2*f≤(xingOddLCM (2^y):ℤ)→
      (2:ℚ)^(h/3)≤∑ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B,
          ((2:ℚ)*(xingDist f n).toNat/n)^2 := by
  -- Reuse the same scale witness as the dyadic proof; its smoothness
  -- condition also provides the protected cardinality.
  obtain ⟨N,hN⟩:=xing_protected_energy_actual 32 2 2 d (by decide)
  filter_upwards [xing_energy_scale_parameters_full,xing_protected_pool_card 32 d (by decide),xing_energy_multiplicity_scale ((k+1)^(k*2^k)) k hk,
    eventually_ge_atTop (max 64 (2*N+32):ℕ)] with h hscale hpool hmult hh
  obtain ⟨y,w,hy,hw,hwl,ht,hbase,hfull⟩:=hscale
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL
  have hJb':J≤2^(d*(Nat.log 2 (3*h)+1)):=hJb.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega : h-y≤3*h)) 1)))
  have hcard:=hpool y J hfull hJ hJb' hJL
  refine ⟨hcard,?_⟩
  intro B f hB hf hfQ
  let Q:=xingOddLCM (2^y)
  let S:Finset ℕ:=(Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q
  have h64:64≤h:=(le_max_left _ _).trans hh
  have hSn:S.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by positivity : 0<2^(3*h-3*h/32)) hcard)
  obtain ⟨n,hn⟩:=hSn
  obtain ⟨hnm,hn0,hnd,_⟩:=Finset.mem_filter.mp hn
  have hLQ:(2:ℕ)^(3*h-1)≤Q:=(Finset.mem_Icc.mp hnm).1.trans (Nat.le_of_dvd (xing_odd_lcm_pos _) hnd)
  have hZL:(2:ℕ)^(2*h)<2^(3*h-1):=Nat.pow_lt_pow_right (by decide) (by omega)
  have hZLI:(2:ℤ)^(2*h)<2^(3*h-1):=by exact_mod_cast hZL
  have hZQ:(2:ℤ)^(2*h)<(Q:ℤ):=by exact_mod_cast hZL.trans_le hLQ
  by_cases hlow:2*f≤(2:ℤ)^(2*h)
  · exact xing_protected_low_frequency h y J h64 B f hB hf (hlow.trans hZLI.le) hcard
  · have hhigh:(2:ℤ)^(2*h)<2*f:=by omega
    have hQ':2*f+(2:ℤ)^(2*h)<2*(Q:ℤ):=by change 2*f≤(Q:ℤ) at hfQ;omega
    let H:ℕ:=2^h
    let Z:ℕ:=2^(2*h)
    let X:ℕ:=3*2^(2*h-2)
    let M:ℕ:=2^(3*h)
    let L:ℕ:=2^(3*h-1)
    have h32:32≤h:=by omega
    have hN1:N≤2*h:=by omega
    have hN2:N≤h-y:=by omega
    have hZ:Z=4*2^(2*h-2):=by
      dsimp [Z]
      conv_lhs => rw [show 2*h=2*h-2+2 by omega,pow_add]
      norm_num;ring
    have hMH:Z*H=M:=by dsimp [Z,H,M];rw [←pow_add];congr 1;omega
    have hLM:M=2*L:=by
      dsimp [M,L]
      conv_lhs=>rw [show 3*h=3*h-1+1 by omega,pow_add,pow_one]
      ring
    have hX0:0<X:=by dsimp [X];positivity
    have hXZ:X≤Z:=by dsimp [X];omega
    have hwidth:Z≤2^2*(Z-X):=by dsimp [X] at *;norm_num;omega
    have hL0:0<L:=by dsimp [L];positivity
    have h4:4*2^2≤2^(h-y):=by norm_num;exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤h-y by omega)
    have hC:2^2*L≤(2^2-1)*(X*H):=by
      norm_num
      have hx:X*H=3*(2^(2*h-2)*H):=by dsimp [X];ring
      rw [hZ,mul_assoc] at hMH
      omega
    have hLX:L≤X*H:=by norm_num at hC;omega
    have hcount:=hN (2*h) h y w y (2^y) X Z L M H (2^(h/16)) k J B f
      hN1 hN2 (by omega) le_rfl (Nat.pow_lt_pow_right (by decide) (by omega)) hw hwl ht le_rfl (by positivity)
      le_rfl hJL hL0 hJ hJb h4 (by omega) hmult hX0 hXZ le_rfl (Nat.pow_lt_pow_right (by decide) (by omega)) hwidth
      (Nat.pow_le_pow_right (by decide) hbase) hLX hMH.le hC (by simpa [Z] using hhigh) (by simpa [Z,Q] using hQ')
    dsimp [H,Z,X,L,M] at hcount
    push_cast at hcount
    rw [←pow_mul] at hcount
    rw [show h*2=2*h by omega] at hcount
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show h/3≤h/2 by omega)).trans (xing_energy_power_saving_large h y B.card _ h32 hy hB hcount)

#print axioms xing_protected_combined_energy
end Erdos287
