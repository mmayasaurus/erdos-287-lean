import Mathlib.Tactic
namespace Erdos287.CompactPole
open scoped BigOperators
/-- The finite tensor partition keeps every cell intersecting the good
part of the original rectangle, provided the outer coordinates are
within the cutoff and there are at most two free inner coordinates.
This states the deterministic geometry of Peng's Lemma 3.2. -/
theorem kernel_cell_rounding {ι : Type*} (S : Finset ι) (x j : ι → ℝ)
    (h delta k : ℝ) (n : ℕ) (hh : 0≤h) (hk : 1≤k)
    (hcard : (S.card:ℝ)≤k) (hn : n≤2)
    (hj : ∀ i∈S, j i+1≤x i+2)
    (houter : h*∑ i∈S,x i≤(995/1000)*delta)
    (hroom : 4*h*k≤(5/1000)*delta) :
    h*(∑ i∈S,(j i+1)) + (n:ℝ)*h*k ≤ delta := by
  have hs : ∑ i∈S,(j i+1) ≤ ∑ i∈S,(x i+2) :=
    Finset.sum_le_sum hj
  have hsum : ∑ i∈S,(x i+2) = (∑ i∈S,x i)+2*(S.card:ℝ) := by
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [hsum] at hs
  have hmul := mul_le_mul_of_nonneg_left hs hh
  have h2 := mul_le_mul_of_nonneg_left hcard (show 0≤2*h by positivity)
  have hn' : (n:ℝ)≤2 := by exact_mod_cast hn
  have h3 := mul_le_mul_of_nonneg_right hn' (mul_nonneg hh (show 0≤k by linarith))
  nlinarith

/-- Uniform slack condition for the tighter mean coefficient. -/
theorem kernel_scale_slack (δ ℓ k h : ℝ) (hδ:0<δ) (hℓ:800<ℓ) (hk:0<k)
    (hh:h=(99/100)*δ/(k*ℓ)) : 4*h*k≤(5/1000)*δ := by
  rw [hh]
  have hl0:0<ℓ:=by linarith
  have h1 : 4*(99/100)*δ≤(5/1000)*δ*ℓ := by
    nlinarith [mul_nonneg hδ.le (show 0≤ℓ-800 by linarith)]
  have hA : 4*((99/100)*δ/(k*ℓ))*k= (4*(99/100)*δ)/ℓ := by
    field_simp
    <;> ring
  rw [hA]
  exact (div_le_iff₀ hl0).2 h1

#print axioms kernel_cell_rounding
#print axioms kernel_scale_slack
end Erdos287.CompactPole
