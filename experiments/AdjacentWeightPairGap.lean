import SurplusAffineCollapse
open scoped BigOperators
namespace Erdos287

/-- A primitive harmonic dependency edge between singleton-deletion
blocks contracts the singleton by a scale-independent factor when
the total denominator ratio is bounded. -/
theorem harmonic_partner_ratio (x y z R : ℚ)
    (hx : 0<x) (hy : x<y) (hz : 0<z)
    (hR : 1<R) (hbound : z≤R*x)
    (he : x*(y+z)=y*z) :
    R*x≤(R-1)*y := by
  have h1 := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hy.le)
  have h2 := mul_pos hx (sub_pos.mpr hR)
  by_contra hn
  push_neg at hn
  have h3 := mul_lt_mul_of_pos_left hn hx
  nlinarith only [h1,h3,he]

/-- A contact from the deleted singleton X to a restored partner y
of another block, with |X-y|≤1, forces quantitative descent. -/
theorem harmonic_contact_contraction (X x y z R : ℚ)
    (hx : 0<x) (hy : x<y) (hz : 0<z) (hR : 1<R)
    (hbound : z≤R*x) (he : x*(y+z)=y*z)
    (hcontact : y≤X+1) (hlarge : 2*(R-1)≤x) :
    (2*R-1)*x ≤ 2*(R-1)*X := by
  have h1 := harmonic_partner_ratio x y z R hx hy hz hR hbound he
  have h2 := mul_le_mul_of_nonneg_left hcontact (sub_nonneg.mpr hR.le)
  nlinarith only [h1,h2,hlarge]

/-- Along a monochromatic chain the product contraction is
multiplicative, without accumulating additive contact errors. -/
theorem monotone_ratio_chain (f : ℕ→ℚ) (c d : ℚ) (n : ℕ)
    (hc : 0≤c) (hd : 0≤d)
    (h : ∀ i<n,c*f (i+1)≤d*f i) :
    c^n*f n≤d^n*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h n (by omega)
    have h2 := ih (fun i hi=>h i (by omega))
    rw [pow_succ,pow_succ]
    calc
      c^n*c*f (n+1) = c^n*(c*f (n+1)) := by ring
      _ ≤ c^n*(d*f n) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hc _)
      _ = d*(c^n*f n) := by ring
      _ ≤ d*(d^n*f 0) := mul_le_mul_of_nonneg_left h2 hd
      _ = d^n*d*f 0 := by ring

#print axioms harmonic_contact_contraction
#print axioms monotone_ratio_chain
end Erdos287
