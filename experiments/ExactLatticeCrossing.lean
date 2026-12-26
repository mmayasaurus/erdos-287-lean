import BoundedPassingMaskPath
open scoped BigOperators
namespace Erdos287

/-- Sharp exact crossing on a rational affine grid: a strict
two-grid-spacing step bound cannot skip a grid target. -/
theorem exact_lattice_crossing (f:ℕ→ℚ) (N:ℕ) (z:ℚ) (B:ℕ)
    (hB:0<B) (hgrid:∀ i≤N,∃ k:ℤ,f i-z=(k:ℚ)/B)
    (hlo:f 0≤z) (hhi:z≤f N)
    (hstep:∀ i<N,|f (i+1)-f i|<2/(B:ℚ)) :
    ∃ i≤N,f i=z := by
  classical
  by_contra! h
  have hb:(0:ℚ)<B:=by exact_mod_cast hB
  have below : ∀ i≤N,f i<z := by
    intro i hi
    induction i with
    | zero=>exact lt_of_le_of_ne hlo (h 0 hi)
    | succ i ih=>
      have hi':i≤N:=by omega
      have hlt:=ih hi'
      by_contra! hge
      have hgt:z<f (i+1):=lt_of_le_of_ne hge (Ne.symm (h (i+1) hi))
      obtain ⟨k,hk⟩ := hgrid i hi'
      obtain ⟨j,hj⟩ := hgrid (i+1) hi
      have hkneg:(k:ℚ)<0 := by
        have hh:(k:ℚ)/B<0 := by rw [←hk]; linarith
        have hh' := (div_lt_iff₀ hb).mp hh
        linarith
      have hjpos:(0:ℚ)<j := by
        have hh : (0:ℚ)<(j:ℚ)/B := by rw [←hj]; linarith
        have hh' := (lt_div_iff₀ hb).mp hh
        linarith
      have hk':k≤-1 := by
        have hk0 : k<0 := by exact_mod_cast hkneg
        omega
      have hj':1≤j := by
        have hj0 : 0<j := by exact_mod_cast hjpos
        omega
      have hdiff : (2:ℚ)/(B:ℚ)≤f (i+1)-f i := by
        have hkj : (2:ℚ)≤(j:ℚ)-(k:ℚ) := by exact_mod_cast (show (2:ℤ)≤j-k by omega)
        have hh := div_le_div_of_nonneg_right hkj hb.le
        rw [sub_div,←hj,←hk] at hh
        linarith
      have hs:=hstep i (by omega)
      rw [abs_of_nonneg (by linarith)] at hs
      linarith
  exact (not_lt_of_ge hhi) (below N le_rfl)
#print axioms exact_lattice_crossing
end Erdos287
