import TerminalMixedParity
import BlockPrimePowerEquivalence
open scoped BigOperators
namespace Erdos287
/-- A unique top prime-power site is forbidden for any target
grid that lacks the valuation, independently of the target value. -/
theorem terminal_unique_power (S:Finset ℕ) (n p e K:ℕ)
    (hp:p.Prime) (he:0<e) (hn:0<n)
    (hd:p^e∣n) (hK:¬p^e∣K)
    (hS:∀ m∈S,0<m)
    (hunique:∀ m∈S,m≠n→¬p^e∣m)
    (hg:(gridMass S).den∣K):n∉S:=by
  classical
  intro hm
  let T:=S.erase n
  let x:=gridMass T
  have hT:∀ m∈T,0<m:=fun m hm=>hS m (Finset.mem_of_mem_erase hm)
  have hx:¬p^e∣x.den:=by
    intro h
    have hD:x.den∣T.lcm id:=by
      apply sum_den_dvd_common
      intro m hm
      have hden:=Rat.den_dvd (1:ℤ) (m:ℤ)
      exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp hden : ((1:ℚ)/m).den∣m).trans (Finset.dvd_lcm hm)
    obtain ⟨m,hm,hdm⟩:=prime_power_lcm_carrier T p e hp he hT (h.trans hD)
    exact hunique m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm) hdm
  have hsub:gridMass S-x=(1:ℚ)/n:=by
    have h:=Finset.sum_erase_add S (fun n:ℕ=>(1:ℚ)/n) hm
    change (∑ m∈S,(1:ℚ)/m)-(∑ m∈T,(1:ℚ)/m)=_
    change (∑ m∈T,(1:ℚ)/m)+(1:ℚ)/n=(∑ m∈S,(1:ℚ)/m) at h
    rw [←h,add_sub_cancel_left]
  have hden:=Rat.sub_den_dvd_lcm (gridMass S) x
  rw [hsub,one_div,Rat.inv_natCast_den_of_pos hn] at hden
  have hv: e≤(Nat.lcm (gridMass S).den x.den).factorization p:=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (gridMass S).den_nz x.den_nz)).mp (hd.trans hden)
  rw [Nat.factorization_lcm (gridMass S).den_nz x.den_nz] at hv
  change e≤max ((gridMass S).den.factorization p) (x.den.factorization p) at hv
  rcases le_max_iff.mp hv with h|h
  · exact hK (((hp.pow_dvd_iff_le_factorization (gridMass S).den_nz).mpr h).trans hg)
  · exact hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h)

/-- The top dyadic site forces adjacent sites selected; a short
prime row hitting either one then contradicts terminal-grid membership. -/
theorem terminal_top_power_contact (S:Finset ℕ) (a M K Q p e m:ℕ)
    (hQ:Q=2^e) (he:0<e) (hQ0:0<Q) (hQK:¬Q∣K)
    (hlo:a<Q) (hhi:Q<M) (htop:M<2*Q)
    (hp:p.Prime) (hpk:¬p∣K) (hm:M/p≤m) (hsmall:poleBudget m<p)
    (hcontact:p∣Q-1∨p∣Q+1)
    (hS:∀ n∈S,0<n∧n≤M) (hg:(gridMass S).den∣K)
    (hgap:gapSafe S a M):False:=by
  have hnot:Q∉S:=by
    apply terminal_unique_power S Q 2 e K (by decide) he hQ0 (by rw [←hQ]) (by simpa [←hQ] using hQK)
      (fun n hn=>(hS n hn).1) _ hg
    intro n hn hne hd
    rw [←hQ] at hd
    obtain ⟨t,ht⟩:=hd
    have ht0:0<t:=by
      by_contra! h
      have ht1:t=0:=by omega
      simp [ht1] at ht
      exact (hS n hn).1.ne' ht
    have hlt:t<2:=by
      by_contra! hh
      have hh':2*Q≤Q*t:=by nlinarith
      rw [←ht] at hh'
      linarith [(hS n hn).2]
    have ht1:t=1:=by omega
    simp [ht1] at ht
    exact hne ht
  have hl:Q-1∈S:=(hgap.2.2 (Q-1) (by omega) (by omega)).resolve_right (by simpa [show Q-1+1=Q by omega] using hnot)
  have hr:Q+1∈S:=(hgap.2.2 Q (by omega) (by omega)).resolve_left hnot
  have hex:=actual_prime_pole_target S M p m K hp hpk hm hsmall hS hg
  exact hcontact.elim (hex _ hl) (hex _ hr)
#print axioms terminal_unique_power
#print axioms terminal_top_power_contact
end Erdos287
