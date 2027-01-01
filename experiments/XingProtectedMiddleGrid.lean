import XingMiddleGrid
import XingProtectedExactGrid
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- Uniform selection probabilities realize every grid target in the
middle half of the smooth pool's mass. -/
theorem xing_protected_middle_grid (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ r:ℕ,
      B.card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
      0<r → (∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q →
      (r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      ∃ T⊆S,∑ n∈T,(1:ℚ)/n=(r:ℚ)/Q := by
  filter_upwards [xing_protected_exact_grid k d hk,eventually_ge_atTop (1:ℕ)] with h hh h1
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B r hB
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
  intro hr hlo hhi
  have hQ:0<Q:=xing_odd_lcm_pos _
  have hmass:∑ n∈S,(1:ℚ)/n<1:=by
    apply xing_odd_pool_mass h (2^y) h1 S
    intro n hn
    obtain ⟨hm,_,hd,_⟩:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
    exact ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,hd⟩
  have hrQ:(r:ℚ)/Q<1:=by linarith
  have hQq:(0:ℚ)<Q:=by exact_mod_cast hQ
  have hrlt:r<Q:=by exact_mod_cast (show (r:ℚ)<Q by exact (div_lt_iff₀ hQq).mp hrQ |>.trans_eq (one_mul _))
  have hlo':(∑ n∈S,(1:ℝ)/n)/4≤(r:ℝ)/Q:=by
    have hh:=(Rat.cast_le (K:=ℝ)).mpr hlo
    push_cast at hh
    exact hh
  have hhi':(r:ℝ)/Q≤3*(∑ n∈S,(1:ℝ)/n)/4:=by
    have hh:=(Rat.cast_le (K:=ℝ)).mpr hhi
    push_cast at hh
    exact hh
  obtain ⟨u,hu1,hu2,hmean⟩:=xing_uniform_mean S ((r:ℝ)/Q) (by positivity) hlo' hhi'
  exact hs J hJ hJb hJL B (fun _=>u) r hB (fun _=>⟨hu1,hu2⟩) hrlt hmass hmean

#print axioms xing_protected_middle_grid
end Erdos287
