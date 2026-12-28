import AllPrimeMenuAllocation
open Filter
open scoped Topology BigOperators
namespace Erdos287
theorem lower_band_row_count (I:Finset (ℕ×ℕ)) (M r d f:ℕ)
    (hM0:0<M) (hM:M≤2^(4*d*r))
    (hI:∀ v∈I,v.1.Prime∧0<v.2∧v.2≤Nat.log v.1 M∧v.1^v.2≤2^(4*f*r))
    (hr:0<r):
    I.card≤2^(4*f*r)*((4*d+4)*r) := by
  have hsub:I⊆(Finset.Icc 1 (2^(4*f*r))).product (Finset.Icc 1 ((4*d+4)*r)):=by
    intro v hv
    obtain ⟨hp,hj,hjlog,hQ⟩:=hI v hv
    have hpj:v.1≤v.1^v.2:=by
      simpa using Nat.pow_le_pow_right hp.pos (show 1≤v.2 by omega)
    have hpow:v.1^v.2≤M:=(Nat.pow_le_pow_right hp.pos hjlog).trans (Nat.pow_log_le_self _ hM0.ne')
    have htwo:2^v.2≤v.1^v.2:=Nat.pow_le_pow_left hp.two_le _
    have hindex:v.2≤4*d*r:=by
      by_contra! h
      exact (not_lt_of_ge (htwo.trans (hpow.trans hM))) (Nat.pow_lt_pow_right (by decide) h)
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨hp.pos,hpj.trans hQ⟩
    · exact Finset.mem_Icc.mpr ⟨hj,hindex.trans (by nlinarith only [hr])⟩
  have hc:=Finset.card_le_card hsub
  simpa [Nat.card_Icc] using hc
#print axioms lower_band_row_count
end Erdos287
