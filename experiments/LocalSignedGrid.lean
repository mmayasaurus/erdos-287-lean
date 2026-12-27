import TerminalParityBudget
open Classical
open scoped BigOperators
namespace Erdos287

def signedGridMass (S:Finset ℕ) (pos:ℕ→Bool):ℚ :=
  ∑ n∈S,if pos n then (1:ℚ)/n else -(1:ℚ)/n

theorem signed_site_den (n:ℕ) (p:Bool) (hn:0<n):
    (if p then (1:ℚ)/n else -(1:ℚ)/n).den=n:=by
  cases p
  · simp only [Bool.false_eq_true,if_false]
    rw [neg_div,Rat.neg_den,one_div,Rat.inv_natCast_den_of_pos hn]
  · change ((1:ℚ)/n).den=n
    rw [one_div,Rat.inv_natCast_den_of_pos hn]

theorem signed_mass_den_dvd (S:Finset ℕ) (pos:ℕ→Bool)
    (hS:∀ n∈S,0<n) : (signedGridMass S pos).den∣S.lcm id:=by
  apply sum_den_dvd_common
  intro n hn
  rw [signed_site_den n (pos n) (hS n hn)]
  exact Finset.dvd_lcm hn

/-- A uniquely occupied prime-power layer survives any signed
sum, not merely a positive reciprocal sum. -/
theorem signed_unique_power_survives (S:Finset ℕ) (pos:ℕ→Bool) (n p e:ℕ)
    (hp:p.Prime) (he:0<e) (hn:n∈S) (hS:∀ m∈S,0<m)
    (hd:p^e∣n) (huniq:∀ m∈S,m≠n→¬p^e∣m) :
    p^e∣(signedGridMass S pos).den:=by
  let T:=S.erase n
  let x:=signedGridMass T pos
  have hT:∀ m∈T,0<m:=fun m hm=>hS m (Finset.mem_of_mem_erase hm)
  have hx:¬p^e∣x.den:=by
    intro h
    obtain ⟨m,hm,hdm⟩:=prime_power_lcm_carrier T p e hp he hT (h.trans (signed_mass_den_dvd T pos hT))
    exact huniq m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm) hdm
  have hsub:signedGridMass S pos-x=(if pos n then (1:ℚ)/n else -(1:ℚ)/n):=by
    have h:=Finset.sum_erase_add S (fun n:ℕ=>if pos n then (1:ℚ)/n else -(1:ℚ)/n) hn
    change (∑ m∈S,if pos m then (1:ℚ)/m else -(1:ℚ)/m)-(∑ m∈T,if pos m then (1:ℚ)/m else -(1:ℚ)/m)=_
    change (∑ m∈T,if pos m then (1:ℚ)/m else -(1:ℚ)/m)+_=_ at h
    rw [←h,add_sub_cancel_left]
  have hden:=Rat.sub_den_dvd_lcm (signedGridMass S pos) x
  rw [hsub,signed_site_den n (pos n) (hS n hn)] at hden
  have hv: e≤(Nat.lcm (signedGridMass S pos).den x.den).factorization p:=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (signedGridMass S pos).den_nz x.den_nz)).mp (hd.trans hden)
  rw [Nat.factorization_lcm (signedGridMass S pos).den_nz x.den_nz] at hv
  change e≤max ((signedGridMass S pos).den.factorization p) (x.den.factorization p) at hv
  rcases le_max_iff.mp hv with h|h
  · exact (hp.pow_dvd_iff_le_factorization (signedGridMass S pos).den_nz).mpr h
  · exact False.elim (hx ((hp.pow_dvd_iff_le_factorization x.den_nz).mpr h))

theorem positive_divisor_close_unique (q n m:ℕ) (hq:2<q)
    (hspan:n≤m+2∧m≤n+2) (hdn:q∣n) (hdm:q∣m) : n=m:=by
  obtain ⟨i,hi⟩:=hdn
  obtain ⟨j,hj⟩:=hdm
  by_contra h
  have hij:i≠j:=by intro he;rw [he] at hi;exact h (hi.trans hj.symm)
  rcases lt_or_gt_of_ne hij with hl|hl
  · have he:q*i+q≤q*j:=by nlinarith
    omega
  · have he:q*j+q≤q*i:=by nlinarith
    omega

/-- At maximal positive valuation, a span of two has exactly one
carrier. For q=2, two even sites would force one to be divisible
by 4, contradicting maximality. -/
theorem local_prime_power_unique (S:Finset ℕ) (a p e n:ℕ)
    (hp:p.Prime) (he:0<e) (hn:n∈S)
    (hS:∀ m∈S,0<m∧a≤m∧m≤a+2)
    (hd:p^e∣n) (hmax:∀ m∈S,¬p^(e+1)∣m) :
    ∀ m∈S,m≠n→¬p^e∣m:=by
  intro m hm hne hdm
  by_cases hq:2<p^e
  · exact hne (positive_divisor_close_unique (p^e) m n hq
      ⟨by linarith [(hS m hm).2.2,(hS n hn).2.1],by linarith [(hS n hn).2.2,(hS m hm).2.1]⟩ hdm hd)
  · have hle:p≤p^e:=by
      have hh:p^1≤p^e:=Nat.pow_le_pow_right hp.pos (by omega)
      simpa using hh
    have hp2:p=2:=by have h:=hp.two_le;omega
    have h2:2≤p^e:=hp.two_le.trans hle
    have he1:e=1:=by
      by_contra! h
      have he2:2≤e:=by omega
      have hh:p^2≤p^e:=Nat.pow_le_pow_right hp.pos he2
      rw [hp2] at hh hq
      norm_num at hh
      omega
    subst p
    subst e
    norm_num at hd hdm hmax
    have hh1:n%2=0:=Nat.mod_eq_zero_of_dvd hd
    have hh2:m%2=0:=Nat.mod_eq_zero_of_dvd hdm
    have h1:n%4≠0:=fun h=>hmax n hn (Nat.dvd_of_mod_eq_zero h)
    have h2:m%4≠0:=fun h=>hmax m hm (Nat.dvd_of_mod_eq_zero h)
    have hnm: n≤m+2:=(by linarith [(hS n hn).2.2,(hS m hm).2.1])
    have hmn: m≤n+2:=(by linarith [(hS m hm).2.2,(hS n hn).2.1])
    omega

/-- No cancellation of any prime-power layer is possible in a
signed change supported on three consecutive positive sites. -/
theorem local_signed_grid_exact (S:Finset ℕ) (a:ℕ) (pos:ℕ→Bool)
    (hS:∀ n∈S,0<n∧a≤n∧n≤a+2):
    (signedGridMass S pos).den=S.lcm id:=by
  have hpos:∀ n∈S,0<n:=fun n hn=>(hS n hn).1
  apply Nat.dvd_antisymm (signed_mass_den_dvd S pos hpos)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases hk0:k=0
  · simp [hk0]
  let C:=S.lcm id
  have hC:0<C:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn=>(hpos n hn).ne'))
  let e:=C.factorization p
  have he:k≤e:=(hp.pow_dvd_iff_le_factorization hC.ne').mp hk
  have he0:0<e:=by omega
  have hpow:p^e∣C:=(hp.pow_dvd_iff_le_factorization hC.ne').mpr le_rfl
  obtain ⟨n,hn,hd⟩:=prime_power_lcm_carrier S p e hp he0 hpos hpow
  have hmax:∀ m∈S,¬p^(e+1)∣m:=by
    intro m hm hd
    have hh: p^(e+1)∣C:=hd.trans (Finset.dvd_lcm hm)
    have h:= (hp.pow_dvd_iff_le_factorization hC.ne').mp hh
    omega
  have hsurv:=signed_unique_power_survives S pos n p e hp he0 hn hpos hd
    (local_prime_power_unique S a p e n hp he0 hn hS hd hmax)
  exact (pow_dvd_pow p he).trans hsurv

/-- Any nontrivial local change above the terminal grid scale
cannot preserve that grid. It requires cross-block compensation. -/
theorem local_signed_grid_obstruction (S:Finset ℕ) (a K:ℕ) (pos:ℕ→Bool)
    (hne:S.Nonempty) (hK:0<K) (ha:K<a)
    (hS:∀ n∈S,0<n∧a≤n∧n≤a+2):
    ¬(signedGridMass S pos).den∣K:=by
  intro h
  rw [local_signed_grid_exact S a pos hS] at h
  obtain ⟨n,hn⟩:=hne
  have hd:n∣K:=(Finset.dvd_lcm hn).trans h
  exact (not_le_of_gt (ha.trans_le (hS n hn).2.1)) (Nat.le_of_dvd hK hd)
#print axioms signed_unique_power_survives
#print axioms local_prime_power_unique
#print axioms local_signed_grid_exact
#print axioms local_signed_grid_obstruction
end Erdos287
