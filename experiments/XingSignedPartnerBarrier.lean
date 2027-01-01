import XingSignedPartnerGrid
open scoped BigOperators
namespace Erdos287

/-- With distinct short cofactors below half the prime, neither
orientation of a pair can clear its leading valuation digit. -/
theorem xing_two_signed_short_barrier (p e c d:ℕ) (s t:Bool)
    (hp:p.Prime) (hc:0<c) (hd:0<d) (hne:c≠d) (hsize:c+d<p):
    p^e∣((if s then (1:ℚ)/(p^e*c:ℕ) else -(1:ℚ)/(p^e*c:ℕ))+
      (if t then (1:ℚ)/(p^e*d:ℕ) else -(1:ℚ)/(p^e*d:ℕ))).den := by
  by_contra! h
  have hh:=xing_two_signed_cofactor_condition p e c d s t hp hc hd h
  have hpn:(0:ℤ)<p:=by exact_mod_cast hp.pos
  cases s <;> cases t <;> simp at hh
  all_goals
    obtain ⟨k,hk⟩:=hh
    have hkb : k=0:=by
      by_contra! hk0
      have h := lt_or_gt_of_ne hk0
      rcases h with hl|hl
      · have hl':k≤ -1:=by omega
        have hm:=mul_le_mul_of_nonneg_left hl' hpn.le
        nlinarith
      · have hl':1≤k:=by omega
        have hm:=mul_le_mul_of_nonneg_left hl' hpn.le
        nlinarith
    simp [hkb] at hk
    omega

/-- Two short carriers do not suffice for a signed grid-preserving
exchange. Every changed carrier requires at least two other carriers
of that same absent prime-power layer. -/
theorem xing_short_exchange_three_carriers (S:Finset ℕ) (pos:ℕ→Bool) (K p e n:ℕ)
    (hp:p.Prime) (he:0<e) (hn:n∈S) (hd:p^e∣n)
    (hS:∀ m∈S,0<m) (hK:¬p^e∣K)
    (hsmall:∀ m∈S,p^e∣m→2*(m/p^e)<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    3≤(S.filter fun m=>p^e∣m).card := by
  classical
  let V:=S.filter fun m=>p^e∣m
  have hnV:n∈V:=Finset.mem_filter.mpr ⟨hn,hd⟩
  by_contra! hcard
  change V.card<3 at hcard
  have hpos:=Finset.card_pos.mpr ⟨n,hnV⟩
  have hex:∃ m∈V,m≠n:=by
    by_contra! h
    have hu:∀ m∈S,m≠n→¬p^e∣m:=fun m hm hne hd=>hne (h m (Finset.mem_filter.mpr ⟨hm,hd⟩))
    exact hK ((xing_signed_unique_power_survives S pos n p e hp he hn hS hd hu).trans hgrid)
  obtain ⟨m,hmV,hmn⟩:=hex
  have hpair:({n,m}:Finset ℕ)⊆V:=Finset.insert_subset_iff.mpr ⟨hnV,Finset.singleton_subset_iff.mpr hmV⟩
  have hc2:({n,m}:Finset ℕ).card=2:=by simp [Ne.symm hmn]
  have hV:V={n,m}:=Finset.eq_of_subset_of_card_le hpair (by omega) |>.symm
  have hm: m∈S∧p^e∣m:=Finset.mem_filter.mp hmV
  have hpaircancel:=xing_two_carrier_signed_cancel S pos p e n m K hp he hn hm.1 (Ne.symm hmn)
    hS hd hm.2 (fun d hdS hdn hdm hdP=>by
      have hdV:d∈V:=Finset.mem_filter.mpr ⟨hdS,hdP⟩
      rw [hV] at hdV
      simp [hdn,hdm] at hdV) hK hgrid
  let c:=n/p^e
  let d:=m/p^e
  have hc:0<c:=Nat.div_pos (Nat.le_of_dvd (hS n hn) hd) (pow_pos hp.pos _)
  have hdc:0<d:=Nat.div_pos (Nat.le_of_dvd (hS m hm.1) hm.2) (pow_pos hp.pos _)
  have hnc:p^e*c=n:=Nat.mul_div_cancel' hd
  have hmd:p^e*d=m:=Nat.mul_div_cancel' hm.2
  have hne:c≠d:=fun h=>hmn (hmd.symm.trans (by rw [←h,hnc]))
  have hsz:c+d<p:=by
    have hnsmall:=hsmall n hn hd
    have hmsmall:=hsmall m hm.1 hm.2
    dsimp [c,d]
    omega
  have hkeep:=xing_two_signed_short_barrier p e c d (pos n) (pos m) hp hc hdc hne hsz
  rw [hnc,hmd] at hkeep
  exact hpaircancel hkeep

#print axioms xing_two_signed_short_barrier
#print axioms xing_short_exchange_three_carriers
end Erdos287
