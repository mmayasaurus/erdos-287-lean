import XingCentralMinorJoin
import XingProtectedCyclicFull
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- An all-scale local existence result for targets that are exact means
of bounded independent probabilities on the surviving smooth grid. -/
theorem xing_protected_exact_residue (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ u:ℕ→ℝ,∀ r:ℤ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n∧u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
      (∑ n∈S,u n/n=(r:ℝ)/Q) →
      ∃ T⊆S,∑ n∈T,((Q/n:ℕ):ZMod Q)=(r:ZMod Q) := by
  filter_upwards [xing_protected_cyclic_full k d hk,eventually_ge_atTop (64:ℕ)] with h hh h64
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B u r hB hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
  intro hr
  apply xing_centered_target_from_tail Q h h64 S u r
  · intro n hn
    obtain ⟨hm,hp,hd,_⟩:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
    exact ⟨hp,hd,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2⟩
  · intro n hn
    have H:=hu n
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  · exact hr
  · have H:=hs J hJ hJb hJL B u hB hu
    apply lt_of_le_of_lt H
    have he:(32:ℝ)≤(2:ℝ)^(h/3):=by
      calc
        32=(2:ℝ)^5:=by norm_num
        _≤_:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 5≤h/3 by omega)
    have hrate:Real.exp (-((2:ℝ)^(h/3))/16)≤Real.exp (-2):=Real.exp_le_exp.mpr (by linarith)
    have h2:2*Real.exp (-2)<1:=by
      rw [Real.exp_neg]
      have ha:3≤Real.exp 2:=by linarith [Real.add_one_le_exp 2]
      have hpos:0<Real.exp 2:=Real.exp_pos _
      apply (mul_inv_lt_iff₀ hpos).mpr
      linarith
    exact (mul_le_mul_of_nonneg_left hrate (by norm_num)).trans_lt h2

#print axioms xing_protected_exact_residue
end Erdos287
