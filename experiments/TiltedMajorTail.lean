import TiltedCenterTransfer
open scoped BigOperators
namespace Erdos287

/-- The zero frequency contributes exactly one. -/
theorem tilted_frequency_zero (Q:ℕ) [NeZero Q] (J:Finset ℕ) (w:ℕ→ZMod Q)
    (u:ℕ→ℝ) (k:ZMod Q): tiltedFrequency Q J w u k 0 = 1 := by
  unfold tiltedFrequency
  simp [AddChar.map_zero_eq_one]

/-- All possibly negative real terms in the transition band are
paid for by their norm. The leading core contribution is at least 1. -/
theorem tilted_major_lower (Q:ℕ) [NeZero Q] (J:Finset ℕ) (w:ℕ→ZMod Q)
    (u:ℕ→ℝ) (k:ZMod Q) (Core Major:Finset (ZMod Q)) (E:ℝ)
    (h0:0∈Core) (hsub:Core⊆Major)
    (hpos:∀ t∈Core,0≤(tiltedFrequency Q J w u k t).re)
    (htail:∀ t∈Major\Core,‖tiltedFrequency Q J w u k t‖≤Real.exp (-4*E)):
    1-((Major\Core).card:ℝ)*Real.exp (-4*E) ≤
      (∑ t∈Major,tiltedFrequency Q J w u k t).re := by
  classical
  let F:=tiltedFrequency Q J w u k
  have hcore:1≤∑ t∈Core,(F t).re:=by
    have hh:=Finset.single_le_sum (f:=fun t=>(F t).re) hpos h0
    rw [show F 0=1 from tilted_frequency_zero Q J w u k,Complex.one_re] at hh
    exact hh
  have ht:-( ((Major\Core).card:ℝ)*Real.exp (-4*E))≤∑ t∈Major\Core,(F t).re:=by
    calc
      _=∑ _t∈Major\Core,-Real.exp (-4*E):=by simp
      _≤_:=Finset.sum_le_sum fun t ht=>by
        have hn:=Complex.abs_re_le_norm (F t)
        linarith [neg_le_abs (F t).re,htail t ht]
  have hsum:=Finset.sum_sdiff (f:=fun t=>(F t).re) hsub
  change _≤Complex.reAddGroupHom (∑ t∈Major,F t)
  rw [map_sum]
  change _≤∑ t∈Major,(F t).re
  linarith

/-- If the tilted mass is in the core and the transition band is
small, we need no nonzero-frequency real-part estimates outside it. -/
theorem tilted_centered_major_budget (Q:ℕ) [NeZero Q] (J:Finset ℕ)
    (w:ℕ→ℕ) (u:ℕ→ℝ) (k:ℕ)
    (Core Major:Finset (ZMod Q)) (E:ℝ)
    (h0:0∈Core) (hsub:Core⊆Major)
    (hm:∑ j∈J,u j*(w j:ℝ)=k)
    (hu:∀ j∈J,0≤u j∧u j≤1)
    (hc:∀ t∈Core,∃ h:ℤ,(h:ZMod Q)=t ∧
      (∀ j∈J,|2*Real.pi*(h:ℝ)*(w j:ℝ)/Q|≤1) ∧
      (∑ j∈J,|2*Real.pi*(h:ℝ)*(w j:ℝ)/Q|^3/3<Real.log 2))
    (henergy:∀ t∈Major\Core,E≤∑ j∈J,u j*(1-u j)*(((t*(w j:ZMod Q)).valMinAbs:ℝ)/Q)^2):
    1-((Major\Core).card:ℝ)*Real.exp (-4*E) ≤
      (∑ t∈Major,tiltedFrequency Q J (fun j=>(w j:ZMod Q)) u (k:ZMod Q) t).re := by
  apply tilted_major_lower Q J (fun j=>(w j:ZMod Q)) u (k:ZMod Q) Core Major E h0 hsub
  · intro t ht
    obtain ⟨h,rfl,hsmall,hcubic⟩:=hc t ht
    exact (tilted_core_real_positive Q J w u k h hm hu hsmall hcubic).le
  · intro t ht
    exact (tilted_frequency_bound Q J (fun j=>(w j:ZMod Q)) u (k:ZMod Q) t hu).trans
      (Real.exp_le_exp.mpr (by linarith [henergy t ht]))

/-- In a nonempty base-family minor-arc certificate the reserve
must contain the entire denominator grid; cheaply reject a deficient
LCM before a Fourier computation. -/
theorem tilted_reserve_lcm_preflight (Q:ℕ) (J B:Finset ℕ)
    (C:ℕ→Finset ℕ) (hB:B.Nonempty)
    (hdiv:∀ j∈J,j∣Q) (hsub:∀ n∈B,C n⊆J)
    (hQ:∀ n∈B,Q∣(C n).lcm id): J.lcm id=Q := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd hdiv
  · obtain ⟨n,hn⟩:=hB
    exact (hQ n hn).trans (Finset.lcm_dvd (fun j hj=>Finset.dvd_lcm (hsub n hn hj)))
#print axioms tilted_centered_major_budget
#print axioms tilted_reserve_lcm_preflight
end Erdos287
