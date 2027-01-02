import CompactPengConcreteMomentData
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Nat
set_option maxHeartbeats 1000000
/-- There exists a single smooth cutoff realizing both the verified moment
model and the reduced Euler error budget, at the actual tightened scale. -/
theorem compact_concrete_joint_moment (n D y:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hy:2≤y) (hylog:80≤Real.log y) (hyupper:Real.log y≤(Real.log N)^(1/3:ℝ)) :
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
    ∃ u:ℝ→ℝ,Antitone u ∧ (∀ t,0≤u t) ∧ (∀ t,u t≤1) ∧ (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
    ‖(∫ z,compactJointEulerIntegrand (compactJointOrder n) (2^(2*(n+2)^6)) D y N
      (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a) z)-
      ((h^(n+4)*fullMoment n 2 (n+1) u h δ:ℝ):ℂ)‖≤(1/10000000000:ℝ)/((n+2:ℝ)^(4*(n+2))) :=by
  let k:=n+2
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
  refine ⟨u,hanti,h0,h1,hs,he,?_⟩
  exact compact_actual_moment_error n D y (by omega) hD hDb hN hscale hy hylog hyupper u h δ m (compactRawConstant k) (compactSmallMellin u a) hg hh hcap hu hs he (by rfl) (compact_raw_constant_nonneg k) hraw hfc hfb hgc (by simpa [m,k,Nat.cast_add] using hgb)
#print axioms compact_concrete_joint_moment
end
end Erdos287.CompactPole
