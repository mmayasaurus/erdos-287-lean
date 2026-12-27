import AdjacentWeightPairGap
namespace Erdos287

/-- For [a,M] with M≤8a and singleton x≥14, a monochromatic
harmonic-contact path cannot contain 31 successive edges. The actual
number of edges is at most 30, regardless of denominator size. -/
theorem monochromatic_chain_depth (a M : ℚ) (f : ℕ→ℚ) (n : ℕ)
    (ha : 0<a) (hM : M≤8*a)
    (hf : ∀ i≤n,a≤f i ∧ f i≤M)
    (h : ∀ i<n, 15*f (i+1)≤14*f i) :
    n<31 := by
  by_contra! hn
  have hh := monotone_ratio_chain f 15 14 31 (by norm_num) (by norm_num)
    (fun i hi=>h i (by omega))
  have h1 := mul_le_mul_of_nonneg_left (hf 31 hn).1 (show 0≤(15:ℚ)^31 by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((hf 0 (by omega)).2.trans hM) (show 0≤(14:ℚ)^31 by positivity)
  norm_num at hh h1 h2
  linarith

/-- Using a slightly larger lower endpoint improves the uniform
depth constant from 30 to 18. -/
theorem monochromatic_chain_depth_large (a M : ℚ) (f : ℕ→ℚ) (n : ℕ)
    (ha : 0<a) (hM : M≤8*a)
    (hf : ∀ i≤n,a≤f i ∧ f i≤M)
    (h : ∀ i<n,9*f (i+1)≤8*f i) :
    n<18 := by
  by_contra! hn
  have hh := monotone_ratio_chain f 9 8 18 (by norm_num) (by norm_num)
    (fun i hi=>h i (by omega))
  have h1 := mul_le_mul_of_nonneg_left (hf 18 hn).1 (show 0≤(9:ℚ)^18 by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((hf 0 (by omega)).2.trans hM) (show 0≤(8:ℚ)^18 by positivity)
  norm_num at hh h1 h2
  linarith

theorem harmonic_contact_contraction_large (X x y z : ℚ)
    (hx : 56≤x) (hy : x<y) (hz : 0<z)
    (hbound : z≤8*x) (he : x*(y+z)=y*z)
    (hcontact : y≤X+1) : 9*x≤8*X := by
  have h1 := harmonic_partner_ratio x y z 8 (by linarith) hy hz (by norm_num) hbound he
  linarith

#print axioms monochromatic_chain_depth
#print axioms monochromatic_chain_depth_large
#print axioms harmonic_contact_contraction_large
end Erdos287
