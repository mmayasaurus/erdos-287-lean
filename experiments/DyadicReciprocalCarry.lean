import SingleSiteDyadicCarries
open scoped BigOperators
namespace Erdos287

/-- Four fixed dyadic threshold levels suffice for every potential
single fractional reciprocal coordinate when the denominator range
has ratio at most 8. This is independent of interval length. -/
theorem reciprocal_single_site_four_carries (n d D a M:ℕ)
    (W v:ℕ→ℕ) (x:ℕ→ℚ)
    (hd:d<n) (ha:0<a) (hM:0<M) (hR:M≤8*a)
    (hD:M∣D) (hD0:0<D)
    (hv:a≤v d ∧ v d≤M) (hvd:v d∣D)
    (hW:W d=D/v d)
    (hx:0≤x d∧x d≤1)
    (hint:∀ j<n,j≠d→∃ z:ℤ,x j=z)
    (hmass:∑ j∈Finset.range n,(W j:ℚ)*x j=D)
    (hcarry:∀ k<4,∃ z:ℤ,
      ∑ j∈Finset.range n,((W j%((D/M)*2^k):ℕ):ℚ)*x j =
        (D%((D/M)*2^k):ℕ)+(((D/M)*2^k:ℕ):ℚ)*(z:ℚ)):
    x d=0∨x d=1:=by
  have hL:0<D/M:=Nat.div_pos (Nat.le_of_dvd hD0 hD) hM
  have hlow:D/M≤W d:=by rw [hW];exact Nat.div_le_div_left hv.2 (ha.trans_le hv.1)
  have hbase:(D/M)*M=D:=Nat.div_mul_cancel hD
  have hdv:W d*v d=D:=by rw [hW];exact Nat.div_mul_cancel hvd
  have hup:W d<(D/M)*2^4:=by
    have hV:0<v d:=ha.trans_le hv.1
    have hm:(D/M)*M≤(D/M)*(8*v d):=by
      exact Nat.mul_le_mul_left _ (hR.trans (Nat.mul_le_mul_left _ hv.1))
    have hh:W d*v d≤((D/M)*8)*v d:=by
      calc
        W d*v d=D:=hdv
        _=(D/M)*M:=hbase.symm
        _≤(D/M)*(8*v d):=hm
        _=((D/M)*8)*v d:=by ring
    have hle:W d≤(D/M)*8:=Nat.le_of_mul_le_mul_right hh hV
    norm_num
    omega
  exact bounded_ratio_single_site_carry n d D (D/M) 4 W x hd hL ⟨hlow,hup⟩ hx hint hmass hcarry

#print axioms reciprocal_single_site_four_carries
end Erdos287
