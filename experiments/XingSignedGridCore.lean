import CompactPrimePole
open Classical
open scoped BigOperators
namespace Erdos287

def xingSignedGridMass (S:Finset ℕ) (pos:ℕ→Bool):ℚ :=
  ∑ n∈S,if pos n then (1:ℚ)/n else -(1:ℚ)/n

theorem xing_signed_site_den (n:ℕ) (p:Bool) (hn:0<n):
    (if p then (1:ℚ)/n else -(1:ℚ)/n).den=n:=by
  cases p
  · simp only [Bool.false_eq_true,if_false]
    rw [neg_div,Rat.neg_den,one_div,Rat.inv_natCast_den_of_pos hn]
  · change ((1:ℚ)/n).den=n
    rw [one_div,Rat.inv_natCast_den_of_pos hn]

theorem xing_signed_mass_den_dvd (S:Finset ℕ) (pos:ℕ→Bool)
    (hS:∀ n∈S,0<n) : (xingSignedGridMass S pos).den∣S.lcm id:=by
  apply CompactPole.sum_den_dvd_common
  intro n hn
  rw [xing_signed_site_den n (pos n) (hS n hn)]
  exact Finset.dvd_lcm hn

/-- A uniquely occupied prime-power layer survives any signed
sum, not merely a positive reciprocal sum. -/
theorem xing_signed_unique_power_survives (S:Finset ℕ) (pos:ℕ→Bool) (n p e:ℕ)
    (hp:p.Prime) (he:0<e) (hn:n∈S) (hS:∀ m∈S,0<m)
    (hd:p^e∣n) (huniq:∀ m∈S,m≠n→¬p^e∣m) :
    p^e∣(xingSignedGridMass S pos).den:=by
  let T:=S.erase n
  let x:=xingSignedGridMass T pos
  have hT:∀ m∈T,0<m:=fun m hm=>hS m (Finset.mem_of_mem_erase hm)
  have hx:¬p^e∣x.den:=by
    intro h
    obtain ⟨m,hm,hdm⟩:=CompactPole.prime_power_lcm_carrier T p e hp he hT (h.trans (xing_signed_mass_den_dvd T pos hT))
    exact huniq m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm) hdm
  have hsub:xingSignedGridMass S pos-x=(if pos n then (1:ℚ)/n else -(1:ℚ)/n):=by
    have h:=Finset.sum_erase_add S (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hn
    change (∑ m∈S,if pos m then (1:ℚ)/m else -(1:ℚ)/m)-(∑ m∈T,if pos m then (1:ℚ)/m else -(1:ℚ)/m)=_
    change (∑ m∈T,if pos m then (1:ℚ)/m else -(1:ℚ)/m)+_=_ at h
    rw [←h,add_sub_cancel_left]
  have hden:=Rat.sub_den_dvd_lcm (xingSignedGridMass S pos) x
  rw [hsub,xing_signed_site_den n (pos n) (hS n hn)] at hden
  have hv: e≤(Nat.lcm (xingSignedGridMass S pos).den x.den).factorization p:=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (xingSignedGridMass S pos).den_nz x.den_nz)).mp (hd.trans hden)
  rw [Nat.factorization_lcm (xingSignedGridMass S pos).den_nz x.den_nz] at hv
  change e≤max ((xingSignedGridMass S pos).den.factorization p) (x.den.factorization p) at hv
  rcases le_max_iff.mp hv with h|h
  · exact (hp.pow_dvd_iff_le_factorization (xingSignedGridMass S pos).den_nz).mpr h
  · exact False.elim (hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h))


#print axioms xing_signed_unique_power_survives
end Erdos287
