import CompactPengKernelAvgCutoff
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Continuous initial ramp with transition width d. Repeated moving
averages produce exactly the degree of smoothness needed for Fourier
integration by parts, with derivative scale 2/d. -/
noncomputable def kernelRamp (d:ℝ) (t:ℝ) : ℝ := max 0 (min 1 (1-t/d))

theorem ramp_properties (d:ℝ) (hd:0<d) :
    Continuous (kernelRamp d) ∧ Antitone (kernelRamp d) ∧
    (∀ t,0≤kernelRamp d t) ∧ (∀ t,kernelRamp d t≤1) ∧
    (∀ t≤0,kernelRamp d t=1) ∧ (∀ t≥d,kernelRamp d t=0) := by
  unfold kernelRamp
  refine ⟨by fun_prop,?_,?_,?_,?_,?_⟩
  · intro a b hab
    have h: a/d≤b/d:=div_le_div_of_nonneg_right hab hd.le
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · intro t
    exact le_max_left _ _
  · intro t
    exact max_le (by norm_num) (min_le_left _ _)
  · intro t ht
    have h:t/d≤0:=div_nonpos_of_nonpos_of_nonneg ht hd.le
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  · intro t ht
    have h:1≤t/d:=(le_div_iff₀ hd).2 (by simpa using ht)
    rw [min_eq_right (by linarith),max_eq_left (by linarith)]

noncomputable def iterKernelAvg (d:ℝ) : ℕ→(ℝ→ℝ)
  | 0 => kernelRamp d
  | n+1 => kernelAvg d (iterKernelAvg d n)

theorem iter_kernel_cutoff (d:ℝ) (n:ℕ) (hd:0<d) :
    ContDiff ℝ n (iterKernelAvg d n) ∧ Antitone (iterKernelAvg d n) ∧
      (∀ t,0 ≤ iterKernelAvg d n t) ∧ (∀ t,iterKernelAvg d n t≤1) ∧
      (∀ t≤0,iterKernelAvg d n t=1) ∧
      (∀ t≥(n+1:ℕ)*d,iterKernelAvg d n t=0) ∧
      (∀ j≤n,∀ t:ℝ, |iteratedDeriv j (iterKernelAvg d n) t|≤(2/d)^j) := by
  induction n with
  | zero =>
    obtain ⟨hc,ha,h0,h1,hL,hU⟩:=ramp_properties d hd
    simp only [iterKernelAvg, Nat.zero_add,Nat.cast_one,one_mul]
    refine ⟨contDiff_zero.2 hc,ha,h0,h1,hL,hU,?_⟩
    intro j hj t
    have he:j=0:=by omega
    subst j
    simpa [abs_of_nonneg (h0 t)] using h1 t
  | succ n ih =>
    obtain ⟨hc,ha,h0,h1,hL,hU,hB⟩:=ih
    have hU' := kernel_avg_endpoints d ((n+1:ℕ)*d) (iterKernelAvg d n) hd hc.continuous hL hU
    have hr:=kernel_avg_range d (iterKernelAvg d n) hd hc.continuous h0 h1
    simp only [iterKernelAvg]
    refine ⟨kernel_avg_smooth d _ n hc,kernel_avg_antitone d _ hd hc.continuous ha,
      hr.1,hr.2,hU'.1,?_,kernel_avg_iterated_bound d _ n hd hc hB⟩
    intro t ht
    apply hU'.2
    push_cast at ht ⊢
    linarith

/-- At any requested finite derivative order there exists an actual
cutoff with all the endpoint, monotonicity and uniform derivative
estimates needed for the kernel. This construction avoids assuming
an auxiliary smooth distribution. -/
theorem kernel_construct_cutoff (n:ℕ) :
    ∃ u:ℝ→ℝ, ContDiff ℝ n u ∧ Antitone u ∧
      (∀ t,0≤u t) ∧ (∀ t,u t≤1) ∧
      (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
      (∀ j≤n,∀ t:ℝ, |iteratedDeriv j u t|≤(2*(n+1:ℕ):ℝ)^j) := by
  let d:ℝ := 1/(n+1:ℕ)
  have hd:0<d:=by positivity
  obtain ⟨hc,ha,h0,h1,hL,hU,hB⟩:=iter_kernel_cutoff d n hd
  refine ⟨iterKernelAvg d n,hc,ha,h0,h1,hL,?_,?_⟩
  · intro t ht
    apply hU
    have he : (n+1:ℕ)*d=1:=by dsimp [d]; field_simp
    rwa [he]
  · intro j hj t
    have he:2/d=(2*(n+1:ℕ):ℝ):=by dsimp [d]; field_simp
    rw [←he]
    exact hB j hj t

#print axioms ramp_properties
#print axioms iter_kernel_cutoff
#print axioms kernel_construct_cutoff
end Erdos287.CompactPole
