import CompactPengJointPhysicalLower
import CompactPengConcreteCountError
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
open scoped FourierTransform Nat
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- At the same smaller sieve scale, the finite, explicit marked
arithmetic sum has the verified physical moment error. -/
theorem compact_concrete_joint_normalized_count (n D y:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hy:2≤y) (hylog:80≤Real.log y) (hyupper:Real.log y≤(Real.log N)^(1/3:ℝ))
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ) (E:ℝ)
    (hδ:δ+2*a≤1/1000) (hNL:N≤L) (hLR:L≤R) (hwindow:N/1000≤(R:ℝ)-L)
    (hA:compactSlopeConditions aSlope (preSieveModulus (2^(2*(n+2)^6)) D))
    (hT:∀ r∈({L,R}:Finset ℕ), (aSlope (compactJointOrder n (.inl 0))*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hE:0≤E)
    (hEb:E≤(10000000000000:ℝ)*((aSlope (compactJointOrder n (.inl 0))*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope (compactJointOrder n (.inl 0))*L+1:ℕ))^2+
           (10000000000000:ℝ)*((aSlope (compactJointOrder n (.inl 0))*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope (compactJointOrder n (.inl 0))*R+1:ℕ))^2)
    (hTh:compactThetaBound (aSlope (compactJointOrder n (.inl 0))*L+1) (aSlope (compactJointOrder n (.inl 0))*R+1) E) :
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
    let U:ℕ:=2^(2*(n+2)^6)
    ∃ u:ℝ→ℝ,∃ hs:∀ t≥1,u t=0,∃ hh:0<h,∃ hcap:(n+2:ℝ)*h≤1,
    let W:=preSieveModulus U D
    let i:=compactJointOrder n (.inl 0)
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN hs
    let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
    let Z:=compactMarkedNormalization n U D y N
    0<Z ∧ 0<I ∧
    |Z*compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*I|≤(2/1000000:ℝ)*((R:ℝ)-L)*I :=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
  let m:=60*k+60
  have hh:0<h:=by unfold h;positivity
  have hcap:(n+2:ℝ)*h≤1:=by
    unfold h
    have hlog:0<Real.log (n+2:ℝ):=by linarith
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<(n+2:ℝ)*Real.log (n+2:ℝ))).2
    nlinarith [mul_nonneg (show 0≤(n+2:ℝ) by positivity) (show 0≤Real.log (n+2:ℝ)-(99/100)*δ by linarith)]
  have hInv:h⁻¹≤(n+2:ℝ)^3:=by
    have hK:10^20≤(k:ℝ):=by simpa [k,Nat.cast_add] using hk
    have hL:8000000<Real.log (k:ℝ):=by simpa [k,Nat.cast_add] using hl
    simpa only [h,k,Nat.cast_add,Nat.cast_ofNat] using (tightened_derivative_budget k δ hK hd hL).1
  obtain ⟨u,hu,hanti,h0,h1,hs,he,hD',hgb,hg⟩:=compact_shared_cutoff_mass k (by omega) a ha ha' (by simpa [k,Nat.cast_add] using haLow)
  have hgc:Continuous (compactSmallMellin u a):=compact_small_mellin_continuous u a ha ha' hu.continuous he
  obtain ⟨hraw,hfc,hfb⟩:=compact_joint_cell_density_data n u h hn hh hcap hInv hu he (fun j hj x=>by convert hD' j hj x using 1 <;> push_cast <;> ring)
  have hMoment:=compact_actual_moment_error n D y (by omega) hD hDb hN hscale hy hylog hyupper u h δ m (compactRawConstant k) (compactSmallMellin u a) hg hh hcap hu hs he (by rfl) (compact_raw_constant_nonneg k) hraw hfc hfb hgc (by simpa [m,k,Nat.cast_add] using hgb)
  have hiNorm:Integrable (compactAugPairNorm k 0 (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a)):=
    (compact_aug_pair_integral k 0 m (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a)
      (by omega) (by omega) hfc hfb hgc hgb).1
  have hi:Integrable (compactAugPairDensity k (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a)):=by
    apply (integrable_norm_iff (compact_aug_density_continuous k _ _ _ hfc hgc).aestronglyMeasurable).mp
    convert hiNorm using 1
    funext z
    exact compact_aug_density_norm k _ _ _ z
  have hc(d:Fin k→ℕ)(hd:d (compactJointOrder n (.inl 0))=1):
      compactMarkedCoeff (compactJointOrder n) N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a) d=
      (compactMarkedRealCoefficient (compactJointOrder n) u a h N (compactJointAdmissible n h δ) d:ℂ):=
    compact_concrete_marked_inverse n u a h δ N m (compactRawConstant k) (2*(m+1:ℕ)) ha ha' hh hcap
      (by omega) (compact_raw_constant_nonneg k) (by positivity) hu hs he (fun j hj x=>hD' j (by omega) x) hraw d hd
  have heval:=compact_joint_state_integral (U:=U) (D:=D) (y:=y) (compactJointOrder n) hN (compactJointCellDensity n u h)
    (compactJointAdmissible n h δ) (compactSmallMellin u a) hi
  have hTerm(p:PrimeDecoration k (preSieveModulus U D)):
      (∫ z:CompactAugCoord k,compactAugPairDensity k (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a) z *
        decorationProduct (fun (q:OutsidePrime (preSieveModulus U D)) v=>markedCappedStateWeight N y (compactJointOrder n (.inl 0)) (compactJointOrder n (.inl 1)) q v
          (compactExpandedFrequency (compactJointOrder n) z.1.1 z.2.1) (compactExpandedFrequency (compactJointOrder n) z.1.2 z.2.2)) p)=
      compactFiniteMarkedState (compactJointOrder n) u a h N y (compactJointAdmissible n h δ) p:=by
    rw [compact_capped_integrand_factor]
    unfold compactFiniteMarkedState
    split_ifs with hp
    · obtain ⟨h1,h2⟩:=compact_capped_mark_one y _ _ p hp
      rw [hc _ h1,hc _ h2]
    · rfl
  have hFull:=compact_marked_full_tuple_sum (W:=preSieveModulus U D) (compactJointOrder n) u a h N y (compactJointAdmissible n h δ) ha ha' hh (by simpa [k,Nat.cast_add] using hcap) hN he
  have hEq:=tsum_congr (L:=SummationFilter.unconditional _) hTerm
  rw [hFull] at hEq
  rw [hEq] at heval
  have hmainC:=hMoment
  rw [heval] at hmainC
  let W:=preSieveModulus U D
  let i:=compactJointOrder n (.inl 0)
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
  let Z:=compactMarkedNormalization n U D y N
  let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f
  have hW:0<W:=preSieveModulus_pos _ _
  have hMk:=compact_capped_main_sum (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he hW
  change (W.totient:ℂ)*(M:ℂ)=_ at hMk
  rw [←hMk] at hmainC
  have hEqC:((preSievedPrimeProduct y W:ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*((W.totient:ℂ)*(M:ℂ))=
      ((Z*M:ℝ):ℂ):=by
    rw [Complex.ofReal_mul,compact_marked_normalization_cast]
    ring
  change ‖((preSievedPrimeProduct y W:ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*((W.totient:ℂ)*(M:ℂ))-(I:ℂ)‖≤_ at hmainC
  rw [hEqC,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hmainC
  have hI:1/(k:ℝ)^(4*k)≤I:=by
    simpa [k,I,h,Nat.cast_add] using compact_joint_physical_lower n u δ hk hd hl hanti h0 h1 hs he
  have hI0:0<I:=(by positivity:0<1/(k:ℝ)^(4*k)).trans_le hI
  have hIc:1/(n+2:ℝ)^(4*(n+2))≤I:=by simpa only [k,Nat.cast_add,Nat.cast_ofNat] using hI
  have hmain:|Z*M-I|≤I/10000000000:=hmainC.trans (by calc
    _=(1/((n+2:ℝ)^(4*(n+2))))/10000000000:=by ring
    _≤_:=div_le_div_of_nonneg_right hIc (by norm_num))
  have hkn:10^6≤k:=by
    have ht:((10^6:ℕ):ℝ)≤k:=by dsimp [k];push_cast;linarith
    exact_mod_cast ht
  have hv:16≤Real.log N:=(calc
    (16:ℝ)=2^4:=by norm_num
    _≤2^1000:=pow_le_pow_right₀ (by norm_num) (by decide)).trans (compact_peng_log_ge_thousand k N (by omega) hscale)
  obtain ⟨hZ,hZb⟩:=compact_marked_normalization_bounds n U D y N hy hylog hv hyupper
  have hZb':Z≤(compactPreSieveModulus U D:ℝ)*(Real.log N)^(k+5):=by
    change compactMarkedNormalization n U D y N≤(preSieveModulus U D:ℝ)*(Real.log N)^(k+5)
    exact hZb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity))
  have hWb:(W:ℝ)≤N^(1/1000:ℝ):=(compact_peng_actual_arithmetic_scales k D N hkn hD hDb hscale).1
  have hcount:=compact_capped_actual_count_error n D L R aSlope u a h δ N E W y hkn hD hDb hscale hN ha ha' hh hcap hanti h0 h1 hs he hu.continuous hδ hW hWb hA hNL hLR hT hE hEb hTh
  change |compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*M|≤N^(976/1000:ℝ) at hcount
  have hcount':|compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*M|≤N^(98/100:ℝ):=
    hcount.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num))
  refine ⟨u,he,hh,hcap,hZ,hI0,?_⟩
  exact compact_peng_small_joint_normalized k D N ((R:ℝ)-L) I Z (compactLogPrimeCount aSlope W L R i lam) M hkn hD hDb hscale hwindow hZ hZb' hI hcount' hmain
#print axioms compact_concrete_joint_normalized_count
end
end Erdos287.CompactPole
