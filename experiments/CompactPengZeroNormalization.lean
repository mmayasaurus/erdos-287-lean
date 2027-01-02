import CompactPengJointPhysicalLower
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin
set_option maxHeartbeats 1000000
def compactZeroNormalization (k U D:ℕ) (N:ℝ):ℝ:=
  (preSieveModulus U D:ℝ)*compactFrozenReal U D^k*(Real.log N)^k

theorem compact_zero_normalization_cast (k U D:ℕ) (N:ℝ):
    (compactZeroNormalization k U D N:ℂ)=(frozenPrimeProduct U D^k*(Real.log N:ℂ)^k)*(preSieveModulus U D:ℂ):=by
  unfold compactZeroNormalization
  push_cast
  rw [compact_frozen_real_cast]
  ring

theorem compact_zero_normalization_bounds (k U D:ℕ) (N:ℝ) (hN:1<N):
    0<compactZeroNormalization k U D N ∧ compactZeroNormalization k U D N≤(preSieveModulus U D:ℝ)*(Real.log N)^k:=by
  obtain ⟨hf,hf1⟩:=compact_frozen_real_bounds U D
  have hW:0<(preSieveModulus U D:ℝ):=by exact_mod_cast preSieveModulus_pos U D
  have hlog:=Real.log_pos hN
  unfold compactZeroNormalization
  refine ⟨by positivity,?_⟩
  have hh:=pow_le_one₀ hf.le hf1 (n:=k)
  calc
    _≤(preSieveModulus U D:ℝ)*1*(Real.log N)^k:=by gcongr
    _=_:=by ring

theorem compact_zero_physical_lower (n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hk:10^20≤(n+2:ℝ)) (hd:1/1000000≤δ) (hl:8000000<Real.log (n+2:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0):
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
    1/(n+2:ℝ)^(4*(n+2))≤h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ:=by
  let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
  have hh:0<h:=by positivity
  have heq:(n+1+1:ℕ)=n+2:=by omega
  have hk' : 10^20≤(n+1+1:ℝ):=by linarith only [hk]
  have hl' : 8000000<Real.log (n+1+1:ℝ):=by rw [show (n:ℝ)+1+1=n+2 by ring];exact hl
  have hb:=tightened_abs_all (n+2) 0 (n+1) u δ (by simpa only [Nat.cast_add,Nat.cast_one] using hk') hd (by simpa only [Nat.cast_add,Nat.cast_one] using hl') (by norm_num) (by omega) hu h0 h1 hs he
  have hscl:scaledMoment (n+2) 0 (n+1) u h δ=h^(n+2+2*0)*fullMoment (n+2) 0 (n+1) u h δ:=actual_scaled_moment_eq (n+2) 0 (n+1) u h δ hh.le
  have hb':(((n+2:ℝ)^(n+2))⁻¹)^4<scaledMoment (n+2) 0 (n+1) u h δ:=by
    simpa only [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring,heq] using hb
  rw [hscl] at hb'
  simp only [Nat.mul_zero,Nat.add_zero] at hb'
  have hL:1/(n+2:ℝ)^(4*(n+2))=(((n+2:ℝ)^(n+2))⁻¹)^4:=by rw [←inv_pow,←pow_mul,Nat.mul_comm];simp [one_div]
  rw [hL]
  exact hb'.le
#print axioms compact_zero_normalization_bounds
#print axioms compact_zero_physical_lower
end
end Erdos287.CompactPole
