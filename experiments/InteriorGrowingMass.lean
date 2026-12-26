import GrowingMassMargin
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- At a fixed distance inside the mass interval (1,2) for the
logarithmic ratio, all real mass hypotheses and reserve budgets
are automatic. Only the top-power separation and endpoint
exceptions remain. -/
theorem eventually_interior_growing_mass (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(4*r)≤M→M<2^(4*(r+1))→
      c*(M:ℝ)≤a→
      1+c≤Real.log (M:ℝ)-Real.log (a:ℝ)→
      Real.log (M:ℝ)-Real.log (a:ℝ)≤2-2*c→
      let B:=4*(r^2+2*r+1)
      let L:=4*(r+1)
      a∉highPowerProductPool P B L → M∉highPowerProductPool P B L →
      (∀ p∈P,∀ q∈P,p≠q → ∀ (i j u v:ℕ),
        (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
        (M ≤ B*p^i) → (M ≤ B*q^j) → (u*p^i+1 ≠ v*q^j)) →
      ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
        |(∑ d∈S,(1:ℚ)/d)-1|≤((r*Nat.log 2 M+1:ℕ):ℚ)/a ∧
        ((r*Nat.log 2 M+1:ℕ):ℝ)/a<c := by
  filter_upwards [eventually_growing_log_protected_mass,eventually_growing_mass_margin c hc] with r hP hh
  obtain ⟨P,hPc,hprime,hfinish⟩:=hP
  refine ⟨P,hPc,hprime,?_⟩
  intro a M ha hw hmlo hmhi haC hloglo hloghi B L haE hME hgap
  let A:=4*r^3
  let K:=max ((64*A*r)^2) (16*A*2^r)
  let J:=r*Nat.log 2 M
  obtain ⟨hhi,hlo,herr⟩:=hh M hmlo hmhi a haC
  have hlogM:Real.log (M:ℝ)≤Real.log ((M+1:ℕ):ℝ):=Real.log_le_log (by exact_mod_cast (show 0<M by omega)) (by exact_mod_cast Nat.le_succ M)
  have haR:(0:ℝ)<a:=by exact_mod_cast ha
  have hsmall:(a:ℝ)⁻¹/2+3/(a:ℝ)≤4/(a:ℝ):=by
    rw [←one_div]
    field_simp
    <;> norm_num
  have hbracketHi:(1:ℝ)+((r*K+J:ℕ):ℝ)/a≤Real.log ((M+1:ℕ):ℝ)-Real.log (a:ℝ):=by linarith
  have hbracketLo:(Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹)/2+3/(a:ℝ)
      + ((3*(r*K+(2*J+1)*r^2*J):ℕ):ℝ)/a≤1:=by linarith
  obtain ⟨S,hS,hgapS,hpS,herrS⟩:=hfinish a M ha hw hmlo hmhi (1:ℚ) haE hME hgap
    (by simpa [A,K,J] using hbracketHi) (by simpa [A,K,J] using hbracketLo)
  exact ⟨S,hS,hgapS,hpS,herrS,herr⟩
#print axioms eventually_interior_growing_mass
end Erdos287
