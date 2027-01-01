import XingExchangePartnerMass
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- If exactly two sites carry a missing prime-power layer, their
signs and cofactors must make the leading cancellation digit zero.
Same-sign and opposite-sign exchanges obey different arithmetic. -/
theorem xing_two_carrier_signed_cancel (S:Finset ℕ) (pos:ℕ→Bool) (p e n m K:ℕ)
    (hp:p.Prime) (he:0<e) (hn:n∈S) (hm:m∈S) (hne:n≠m)
    (hS:∀ d∈S,0<d) (hpn:p^e∣n) (hpm:p^e∣m)
    (huniq:∀ d∈S,d≠n→d≠m→¬p^e∣d)
    (hK:¬p^e∣K) (hgrid:(xingSignedGridMass S pos).den∣K):
    ¬p^e∣((if pos n then (1:ℚ)/n else -(1:ℚ)/n)+(if pos m then (1:ℚ)/m else -(1:ℚ)/m)).den := by
  let T:=S\{n,m}
  let x:=xingSignedGridMass T pos
  let z:ℚ:=(if pos n then (1:ℚ)/n else -(1:ℚ)/n)+(if pos m then (1:ℚ)/m else -(1:ℚ)/m)
  have hT:∀ d∈T,0<d:=fun d hd=>hS d (Finset.mem_sdiff.mp hd).1
  have hx:¬p^e∣x.den:=by
    intro hd
    obtain ⟨d,hdT,hpd⟩:=CompactPole.prime_power_lcm_carrier T p e hp he hT
      (hd.trans (xing_signed_mass_den_dvd T pos hT))
    have hnd:d≠n:=fun h=>(Finset.mem_sdiff.mp hdT).2 (by simp [h])
    have hmd:d≠m:=fun h=>(Finset.mem_sdiff.mp hdT).2 (by simp [h])
    exact huniq d (Finset.mem_sdiff.mp hdT).1 hnd hmd hpd
  have hpair:({n,m}:Finset ℕ)⊆S:=Finset.insert_subset_iff.mpr ⟨hn,Finset.singleton_subset_iff.mpr hm⟩
  have hs:=Finset.sum_sdiff (f:=fun d:ℕ=>if pos d then (1:ℚ)/d else -(1:ℚ)/d) hpair
  have heq: xingSignedGridMass S pos-x=z:=by
    simp only [Finset.sum_insert (show n∉({m}:Finset ℕ) from by simpa using hne),Finset.sum_singleton] at hs
    change (∑ d∈S,if pos d then (1:ℚ)/d else -(1:ℚ)/d)-(∑ d∈T,if pos d then (1:ℚ)/d else -(1:ℚ)/d)=z
    change (∑ d∈T,if pos d then (1:ℚ)/d else -(1:ℚ)/d)+z=_ at hs
    linarith
  intro hz
  have hl:=Rat.sub_den_dvd_lcm (xingSignedGridMass S pos) x
  rw [heq] at hl
  have hv:e≤(Nat.lcm (xingSignedGridMass S pos).den x.den).factorization p:=
    (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (xingSignedGridMass S pos).den_nz x.den_nz)).mp (hz.trans hl)
  rw [Nat.factorization_lcm (xingSignedGridMass S pos).den_nz x.den_nz] at hv
  change e≤max ((xingSignedGridMass S pos).den.factorization p) (x.den.factorization p) at hv
  rcases le_max_iff.mp hv with h|h
  · exact hK (((hp.pow_dvd_iff_le_factorization (xingSignedGridMass S pos).den_nz).mpr h).trans hgrid)
  · exact hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h)

#print axioms xing_two_carrier_signed_cancel
end
end Erdos287
