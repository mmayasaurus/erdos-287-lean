import XingMiddleGrid
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Scaling every odd reserve denominator by the same positive tag
transports the entire exact grid. In particular a tag of 2 gives
an even reserve with odd neighbors. -/
theorem xing_scaled_middle_grid (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ r d:ℕ,
      B.card≤2^(5*h/2) → 0<d →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      let P:=S.image fun n=>d*n
      0<r → (∑ n∈P,(1:ℚ)/n)/4≤(r:ℚ)/(d*Q) →
      (r:ℚ)/(d*Q)≤3*(∑ n∈P,(1:ℚ)/n)/4 →
      ∃ T⊆P,∑ n∈T,(1:ℚ)/n=(r:ℚ)/(d*Q) := by
  filter_upwards [xing_middle_grid k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B r d hB hd
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  let P:=S.image fun n=>d*n
  intro hr hlo hhi
  have hdQ:(0:ℚ)<d:=by exact_mod_cast hd
  have hQ:(0:ℚ)<Q:=by exact_mod_cast xing_odd_lcm_pos (2^y)
  have hinj:Function.Injective (fun n:ℕ=>d*n):=fun n m he=>Nat.eq_of_mul_eq_mul_left hd he
  have hsum:∀ U:Finset ℕ,∑ n∈U.image (fun n=>d*n),(1:ℚ)/n=(∑ n∈U,(1:ℚ)/n)/d:=by
    intro U
    rw [Finset.sum_image (fun a _ b _ hab=>hinj hab),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    push_cast
    ring
  rw [hsum S] at hlo hhi
  have hscale:(r:ℚ)/(d*Q)=((r:ℚ)/Q)/d:=by ring
  rw [hscale] at hlo hhi
  have hlo':(∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q:=by
    apply (div_le_div_iff_of_pos_right hdQ).mp
    convert hlo using 1
    ring
  have hhi':(r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4:=by
    apply (div_le_div_iff_of_pos_right hdQ).mp
    convert hhi using 1
    ring
  obtain ⟨T,hT,he⟩:=hs B r hB hr hlo' hhi'
  refine ⟨T.image (fun n=>d*n),Finset.image_subset_image hT,?_⟩
  rw [hsum T,he,←hscale]

#print axioms xing_scaled_middle_grid
end Erdos287
