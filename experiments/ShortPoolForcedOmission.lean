import TerminalIntervalEntropy
import HighRowContact
open scoped BigOperators
namespace Erdos287

/-- If both adjacent denominator sites carry primes outside the
common-pool exceptional set, neither can be retained in a passing
mask. This is the endpoint-aware version of the forced-hole
criterion. -/
theorem endpoint_pool_forced_contact (A J P:Finset ℕ) (a M L U D p q d:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpP:p∈P) (hqP:q∈P)
    (hpM:p≤M) (hqM:q≤M) (hph:M<p*p) (hqh:M<q*q)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (hg:gapSafe A a M) (had:a≤d) (hdM:d<M)
    (hpoolp:ordinaryRowCofactors A p⊆J) (hpoolq:ordinaryRowCofactors A q⊆J)
    (hD:0<D) (hdiv:∀ c∈J,c∣D)
    (hppass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hqpass:(∑ n∈A,Nat.lcmUpto M/n)%q=0)
    (hpd:p∣d) (hqd:q∣d+1)
    (hpex:p∉possibleBadPrimes P (numeratorValues J D))
    (hqex:q∉possibleBadPrimes P (numeratorValues J D)) : False := by
  letI : Fact p.Prime:=⟨hp⟩
  have hnotp:d∉A := by
    intro hd
    apply hpex
    apply common_pool_retained_exception A J P M p D hpP hpM hph hA hpoolp hD hdiv hppass
    obtain ⟨j,rfl⟩:=hpd
    exact ⟨j,(ordinary_row_image_mem A p j hp.pos).mpr hd⟩
  letI : Fact q.Prime:=⟨hq⟩
  have hnotq:d+1∉A := by
    intro hd
    apply hqex
    apply common_pool_retained_exception A J P M q D hqP hqM hqh hA hpoolq hD hdiv hqpass
    obtain ⟨j,hj⟩:=hqd
    exact ⟨j,(ordinary_row_image_mem A q j hq.pos).mpr (hj ▸ hd)⟩
  exact (hg.2.2 d had hdM).elim hnotp hnotq

/-- A common endpoint interval works for all primes within a band,
so the counted exceptional set is independent of the hypothetical
selected mask. -/
theorem actual_band_contact (A P:Finset ℕ) (a M L U D p q d:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpP:p∈P) (hqP:q∈P)
    (hpM:p≤M) (hqM:q≤M) (hph:M<p*p) (hqh:M<q*q)
    (hL:0<L) (hpL:L≤p) (hqL:L≤q) (hpU:p≤U) (hqU:q≤U)
    (ha:0<a) (hA:A⊆Finset.Icc a M)
    (hg:gapSafe A a M) (had:a≤d) (hdM:d<M)
    (hD:0<D) (hdiv:∀ c∈Finset.Icc ((a+U-1)/U) (M/L),c∣D)
    (hppass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hqpass:(∑ n∈A,Nat.lcmUpto M/n)%q=0)
    (hpd:p∣d) (hqd:q∣d+1)
    (hpex:p∉possibleBadPrimes P (numeratorValues (Finset.Icc ((a+U-1)/U) (M/L)) D))
    (hqex:q∉possibleBadPrimes P (numeratorValues (Finset.Icc ((a+U-1)/U) (M/L)) D)) : False := by
  have hA':∀ n∈A,a≤n ∧ n≤M:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  exact endpoint_pool_forced_contact A _ P a M L U D p q d hp hq hpP hqP hpM hqM hph hqh
    (fun n hn=>⟨ha.trans_le (hA' n hn).1,(hA' n hn).2⟩) hg had hdM
    (common_endpoint_cofactors A a M p L U hp.pos hL hpL hpU hA')
    (common_endpoint_cofactors A a M q L U hq.pos hL hqL hqU hA')
    hD hdiv hppass hqpass hpd hqd hpex hqex
#print axioms endpoint_pool_forced_contact
#print axioms actual_band_contact
end Erdos287
