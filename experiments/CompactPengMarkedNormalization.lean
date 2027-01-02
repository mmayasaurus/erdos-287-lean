import CompactPengCappedMainSum
import CompactPengKernelAbsoluteJL
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000

def compactFrozenReal (U D:ℕ):ℝ:=∏ p∈preSievePrimes U D,(1-1/(p:ℝ))

theorem compact_frozen_real_cast (U D:ℕ):
    (compactFrozenReal U D:ℂ)=frozenPrimeProduct U D:=by
  unfold compactFrozenReal frozenPrimeProduct
  push_cast
  rfl

theorem compact_frozen_real_bounds (U D:ℕ):
    0<compactFrozenReal U D ∧ compactFrozenReal U D≤1:=by
  unfold compactFrozenReal
  have h(p:ℕ)(hp:p∈preSievePrimes U D):0<1-1/(p:ℝ):=by
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le
    have hlt:1/(p:ℝ)<1:=(div_lt_one (by linarith:0<(p:ℝ))).2 (by linarith)
    linarith
  refine ⟨Finset.prod_pos h,Finset.prod_le_one₀ (fun p hp=>(h p hp).le) (fun p hp=>?_ )⟩
  have ht:0≤1/(p:ℝ):=by positivity
  linarith

def compactMarkedNormalization (n U D y:ℕ) (N:ℝ):ℝ:=
    ((preSieveModulus U D).totient:ℝ)*(preSievedPrimeProduct y (preSieveModulus U D))⁻¹*
      compactFrozenReal U D^n*(Real.log N)^n

theorem compact_marked_normalization_cast (n U D y:ℕ) (N:ℝ):
    (compactMarkedNormalization n U D y N:ℂ)=
    ((preSievedPrimeProduct y (preSieveModulus U D):ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*
      ((preSieveModulus U D).totient:ℂ):=by
  unfold compactMarkedNormalization
  push_cast
  rw [compact_frozen_real_cast]
  ring

theorem compact_marked_normalization_bounds (n U D y:ℕ) (N:ℝ)
    (hy:2≤y) (hylog:80≤Real.log (y:ℝ)) (hv:16≤Real.log N)
    (hyupper:Real.log (y:ℝ)≤(Real.log N)^(1/3:ℝ)):
    0<compactMarkedNormalization n U D y N ∧
    compactMarkedNormalization n U D y N≤(preSieveModulus U D:ℝ)*(Real.log N)^(n+5):=by
  let v:=Real.log N
  have hv0:0<v:=by dsimp [v];linarith
  obtain ⟨hp,hpi⟩:=compact_small_prime_normalization (W:=preSieveModulus U D) hy hylog (by linarith) hyupper
  obtain ⟨hf,hf1⟩:=compact_frozen_real_bounds U D
  have hphi:0<((preSieveModulus U D).totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (preSieveModulus_pos U D)
  have hphi1:((preSieveModulus U D).totient:ℝ)≤preSieveModulus U D:=by exact_mod_cast Nat.totient_le _
  have hpi5:(preSievedPrimeProduct y (preSieveModulus U D))⁻¹≤v^5:=by
    apply hpi.trans
    calc
      _≤(2*v)^4:=pow_le_pow_left₀ (by positivity) (by dsimp [v];linarith) _
      _=16*v^4:=by ring
      _≤v*v^4:=mul_le_mul_of_nonneg_right hv (by positivity)
      _=v^5:=by ring
  unfold compactMarkedNormalization
  refine ⟨by positivity,?_⟩
  change _≤(preSieveModulus U D:ℝ)*v^(n+5)
  calc
    _≤(preSieveModulus U D:ℝ)*v^5*1*v^n:=by
      gcongr
      exact pow_le_one₀ hf.le hf1
    _=_:=by rw [pow_add];ring

#print axioms compact_marked_normalization_bounds
end
end Erdos287.CompactPole
