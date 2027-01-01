import XingSignedRowMultipleDigitsZero
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The entire missing prime-power row can be split off from a signed
grid-preserving correction. If its exact integral cofactor numerator
is smaller in absolute value than p, its total contribution vanishes. -/
theorem xing_signed_row_multidigit_exact (S:Finset ℕ) (pos:ℕ→Bool) (p e k K D:ℕ) (N:ℤ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n) (hK:¬p^e∣K)
    (hD:0<D) (hpd:p^(e+k)∣D) (hsmall:-(p:ℤ)^(k+1)<N∧N<(p:ℤ)^(k+1))
    (hrow:xingSignedGridMass (S.filter fun n=>p^e∣n) pos=(N:ℚ)/D)
    (hgrid:(xingSignedGridMass S pos).den∣K): N=0 := by
  let V:=S.filter fun n=>p^e∣n
  let T:=S.filter fun n=>¬p^e∣n
  have hT:∀ n∈T,0<n:=fun n hn=>hS n (Finset.mem_filter.mp hn).1
  have hx:¬p^e∣(xingSignedGridMass T pos).den:=by
    intro hd
    obtain ⟨n,hn,hpn⟩:=CompactPole.prime_power_lcm_carrier T p e hp he hT
      (hd.trans (xing_signed_mass_den_dvd T pos hT))
    exact (Finset.mem_filter.mp hn).2 hpn
  have hd:Disjoint T V:=Finset.disjoint_left.mpr (fun n ht hv=>(Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hv).2)
  have hu:T∪V=S:=by
    ext n
    simp [T,V]
    tauto
  have hs:xingSignedGridMass S pos=xingSignedGridMass T pos+xingSignedGridMass V pos:=by
    unfold xingSignedGridMass
    nth_rw 1 [←hu]
    rw [Finset.sum_union hd]
  change xingSignedGridMass V pos=(N:ℚ)/D at hrow
  rw [hs,hrow] at hgrid
  exact xing_signed_row_multiple_digits_zero _ N D K p e k hp hD hpd hsmall hx hK hgrid
#print axioms xing_signed_row_multidigit_exact
end
end Erdos287
