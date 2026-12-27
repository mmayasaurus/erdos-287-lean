import SingleSiteConvexBarrier
open scoped BigOperators
namespace Erdos287

/-- Exact finite cover of possible core targets using their shared
denominator grid. Each range can have its own dual multiplier. -/
theorem shared_grid_target_cover {ι:Type*} [DecidableEq ι]
    (J:Finset ι) (x:ι→ℚ) (C:ι→ℕ) (y:ℚ) (B:ℕ)
    (hs:(∑ i∈J,x i)+y=1)
    (hx:∀ i∈J,(x i).den∣C i) (hy:y.den∣B)
    (L U:ℚ) (hlo:L≤y) (hhi:y≤U)
    (D:Finset (ℚ×ℚ))
    (hcover:∀ z:ℚ,z.den∣Nat.gcd (J.lcm C) B→L≤z→z≤U→
      ∃ r∈D,r.1≤z∧z≤r.2)
    (hbad:∀ r∈D, r.1≤y→y≤r.2→False):False:=by
  have hden:(∑ i∈J,x i).den∣J.lcm C:=
    sum_den_dvd_common _ _ _ (fun i hi=>(hx i hi).trans (Finset.dvd_lcm hi))
  have hygrid:y.den∣Nat.gcd (J.lcm C) B:=by
    have hh:=row_shared_grid y (∑ i∈J,x i) 1 B (J.lcm C) 1 (by linarith) hy hden (by decide)
    simpa [Nat.gcd_comm] using hh
  obtain ⟨r,hr,hl,hh⟩:=hcover y hygrid hlo hhi
  exact hbad r hr hl hh

/-- Strictly positive slack in a target-conditioned certificate
can be retained across an entire interval around the target. -/
theorem target_dual_radius (A lam E t ε z:ℚ)
    (he:0≤ε) (hs:E+|lam| *ε<A-lam*t)
    (hz:|z-t|≤ε):E<A-lam*z:=by
  have h:=mul_le_mul_of_nonneg_left hz (abs_nonneg lam)
  have habs:lam*(z-t)≤|lam| *|z-t|:=by rw [←abs_mul]; exact le_abs_self _
  linarith

#print axioms shared_grid_target_cover
#print axioms target_dual_radius
end Erdos287
