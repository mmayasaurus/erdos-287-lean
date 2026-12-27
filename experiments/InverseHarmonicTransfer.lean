import InverseHarmonicDepth
namespace Erdos287

theorem singleton_lt_half (M x y z : ℚ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hyb : y≤M) (hzb : z≤M) (hne : y≠z)
    (he : x*(y+z)=y*z) : 2*x<M := by
  have hM : 0<M := hy.trans_le hyb
  have e : (1:ℚ)/x=1/y+1/z := by field_simp; nlinarith
  have h1 : (1:ℚ)/M≤1/y := one_div_le_one_div_of_le hy hyb
  have h2 : (1:ℚ)/M≤1/z := one_div_le_one_div_of_le hz hzb
  have h3 : y<M ∨ z<M := by rcases lt_or_eq_of_le hyb with h|h; exact Or.inl h; right; exact lt_of_le_of_ne hzb (by intro hz'; apply hne; linarith)
  have hh : (2:ℚ)/M<1/x := by
    rw [show (2:ℚ)/M=1/M+1/M by ring]
    rcases h3 with h|h
    · have hh := one_div_lt_one_div_of_lt hy h
      linarith
    · have hh := one_div_lt_one_div_of_lt hz h
      linarith
  exact (div_lt_div_iff₀ hM hx).mp hh |>.trans_le (by ring_nf; exact le_rfl)

theorem actual_harmonic_chain_depth (a M : ℚ) (f y z : ℕ→ℚ) (n : ℕ)
    (ha : 100≤a) (hM : M≤(74/10)*a)
    (hf : ∀ i≤n,a≤f i ∧ 2*f i<M)
    (hy : ∀ i<n,0<y i)
    (hz : ∀ i<n,0<z i ∧ z i≤M)
    (he : ∀ i<n,f i*(y i+z i)=y i*z i)
    (hc : ∀ i<n,y i≤f (i+1)+1) : n<6 := by
  let phi : ℕ→ℚ := fun i=>M/f i
  have hpos : 0<a := by linarith
  have hm : 0<M := by have hh:=hf 0 (by omega);linarith
  have herr : M/(a*(a+1))≤74/1000 := by
    apply (div_le_iff₀ (by positivity : 0<a*(a+1))).mpr
    have hh : 100≤a+1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hh hpos.le]
  apply harmonic_potential_depth phi (M/(a*(a+1))) n herr
  · intro i hi
    have hfi := hf i hi
    have hfp : 0<f i := hpos.trans_le hfi.1
    constructor
    · exact (lt_div_iff₀ hfp).mpr (by linarith)
    · exact (div_le_iff₀ hfp).mpr (by nlinarith)
  · intro i hi
    exact inverse_contact_drop M a (f (i+1)) (f i) (y i) (z i)
      hm hpos (hf (i+1) (by omega)).1
      (hpos.trans_le (hf i (by omega)).1) (hy i hi) (hz i hi).1
      (hz i hi).2 (he i hi) (hc i hi)

#print axioms singleton_lt_half
#print axioms actual_harmonic_chain_depth
end Erdos287
