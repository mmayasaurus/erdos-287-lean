import CompactPengSingleMomentJoin
import CompactPengSingleCountError
import CompactPengSmallJointPayment
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
open scoped FourierTransform Nat
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- At the same smaller sieve scale, the finite, explicit marked
arithmetic sum has the verified physical moment error. -/
theorem compact_concrete_single_shared_count (n D:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ) (E:ℝ)
    (hδ:δ≤1/1000) (hNL:N≤L) (hLR:L≤R) (hwindow:N/1000≤(R:ℝ)-L)
    (hA:compactSlopeConditions aSlope (preSieveModulus (2^(2*(n+2)^6)) D))
    (hT:∀ r∈({L,R}:Finset ℕ), (aSlope (compactSingleOrder n (.inl 0))*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hE:0≤E)
    (hEb:E≤(10000000000000:ℝ)*((aSlope (compactSingleOrder n (.inl 0))*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope (compactSingleOrder n (.inl 0))*L+1:ℕ))^2+
           (10000000000000:ℝ)*((aSlope (compactSingleOrder n (.inl 0))*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope (compactSingleOrder n (.inl 0))*R+1:ℕ))^2)
    (hTh:compactThetaBound (aSlope (compactSingleOrder n (.inl 0))*L+1) (aSlope (compactSingleOrder n (.inl 0))*R+1) E)
    (u:ℝ→ℝ) (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hanti:Antitone u) (h0:∀ t,0≤u t)
    (h1:∀ t,u t≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD':∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j)
    (h:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))) :
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let i:=compactSingleOrder n (.inl 0)
    let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
    let I:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
    let Z:=compactSingleNormalization n U D N
    0<Z ∧ 0<I ∧
    |Z*compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*I|≤(2/1000000:ℝ)*((R:ℝ)-L)*I :=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let i:=compactSingleOrder n (.inl 0)
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
  let I:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
  let Z:=compactSingleNormalization n U D N
  let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f
  obtain ⟨hIc,hmain⟩:=compact_concrete_single_moment n D hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale u hu hanti h0 h1 hs he hD' h hh hcap hdef
  have hI:1/(k:ℝ)^(4*k)≤I:=by simpa only [k,I,Nat.cast_add,Nat.cast_ofNat] using hIc
  have hI0:0<I:=(by positivity:0<1/(k:ℝ)^(4*k)).trans_le hI
  have hkn:10^6≤k:=by
    have ht:((10^6:ℕ):ℝ)≤k:=by dsimp [k];push_cast;linarith
    exact_mod_cast ht
  have hv:16≤Real.log N:=(calc
    (16:ℝ)=2^4:=by norm_num
    _≤2^1000:=pow_le_pow_right₀ (by norm_num) (by decide)).trans (compact_peng_log_ge_thousand k N (by omega) hscale)
  obtain ⟨hZ,hZb'⟩:=compact_single_normalization_bounds n U D N hN (by linarith)
  have hWb:(W:ℝ)≤N^(1/1000:ℝ):=(compact_peng_actual_arithmetic_scales k D N hkn hD hDb hscale).1
  have hcount:=compact_single_actual_count_error n D L R aSlope u h δ N E W i hkn hD hDb hscale hN hh hcap hanti h0 h1 hs he hu.continuous hδ (preSieveModulus_pos U D) hWb hA hNL hLR hT hE hEb hTh
  change |compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*M|≤N^(976/1000:ℝ) at hcount
  have hcount':|compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*M|≤N^(98/100:ℝ):=
    hcount.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num))
  refine ⟨hZ,hI0,?_⟩
  exact compact_peng_small_joint_normalized k D N ((R:ℝ)-L) I Z (compactLogPrimeCount aSlope W L R i lam) M hkn hD hDb hscale hwindow hZ hZb' hI hcount' hmain
#print axioms compact_concrete_single_shared_count
end
end Erdos287.CompactPole
