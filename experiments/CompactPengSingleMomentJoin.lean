import CompactPengSingleIntegralArithmetic
import CompactPengSinglePhysicalLower
import CompactPengSinglePoleMoment
import CompactPengSingleIntegralReduced
import CompactPengConcreteMomentData
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin
open scoped FourierTransform Nat
set_option maxHeartbeats 2000000
theorem compact_concrete_single_moment (n D:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (u:ℝ→ℝ) (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hanti:Antitone u) (h0:∀ t,0≤u t)
    (h1:∀ t,u t≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD':∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j)
    (h:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) 
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))):
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he (compactSingleOrder n (.inl 0))
    let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f
    let I:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
    let Z:=compactSingleNormalization n U D N
    1/(n+2:ℝ)^(4*(n+2))≤I ∧ |Z*M-I|≤I/10000000000 :=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he (compactSingleOrder n (.inl 0))
  let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f
  let I:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
  let Z:=compactSingleNormalization n U D N
  let m:=60*k+60
  have hInv:h⁻¹≤(n+2:ℝ)^3:=by
    have hK:10^20≤(k:ℝ):=by simpa [k,Nat.cast_add] using hk
    have hL:8000000<Real.log (k:ℝ):=by simpa [k,Nat.cast_add] using hl
    rw [hdef]
    simpa only [k,Nat.cast_add,Nat.cast_ofNat] using (tightened_derivative_budget k δ hK hd hL).1
  obtain ⟨hraw,hfc,hfb⟩:=compact_joint_cell_density_data n u h hn hh hcap hInv hu he hD'
  let f:=compactJointCellDensity n u h
  let A:=compactJointAdmissible n h δ
  have hi:Integrable (compactTensorDensity k f A):=by
    unfold compactTensorDensity
    apply integrable_finsetSum
    intro j hj
    apply Integrable.fintype_prod
    intro i
    have H := (compact_weighted_integral (f i (j i)) 0 m _ (hfc i (j i)) (by positivity) (by omega) (hfb i (j i))).1
    have H':Integrable (fun s=>‖f i (j i) s‖):=by simpa using H
    exact (integrable_norm_iff (hfc i (j i)).aestronglyMeasurable).mp H' 
  have hE:=compact_single_integral_reduced (k:=k) (D:=D) (compactSingleOrder n) (by omega) m (by omega) (by rfl) hD hDb hscale f A hfc hfb
  have hP:=compact_single_pole_moment n hN u h δ m (compactRawConstant k) hh hcap hu hs he (by omega) (compact_raw_constant_nonneg k) hraw
  have hM:=compact_single_integral_arithmetic n U D u h δ N m (compactRawConstant k) hh hcap (by omega) (compact_raw_constant_nonneg k) hN hu hs he hraw hi
  change ‖(∫ z,compactSingleEulerIntegrand (compactSingleOrder n) U D N f A z)-∫ z,compactSinglePoleIntegrand (compactSingleOrder n) N f A z‖≤_ at hE
  have hPole:(∫ z,compactSinglePoleIntegrand (compactSingleOrder n) N f A z)=(I:ℂ):=by
    unfold compactSinglePoleIntegrand compactZeroPair f A I
    simpa only [mul_assoc] using hP
  rw [hM,hPole] at hE
  change ‖((Z*M:ℝ):ℂ)-(I:ℂ)‖≤_ at hE
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hE
  have hI:1/(n+2:ℝ)^(4*(n+2))≤I:=by
    unfold I
    rw [hdef]
    exact compact_single_physical_lower n u δ hk hd hl hanti h0 h1 hs he
  refine ⟨hI,hE.trans ?_⟩
  calc
    _=(1/((k:ℝ)^(4*k)))/10000000000:=by ring
    _≤_:=div_le_div_of_nonneg_right (by simpa [k] using hI) (by norm_num)
#print axioms compact_concrete_single_moment
end
end Erdos287.CompactPole
