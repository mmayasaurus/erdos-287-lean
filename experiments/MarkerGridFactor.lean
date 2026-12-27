import BandMarkerFactor
import MaximalLCMCarrier
open scoped BigOperators
namespace Erdos287

/-- Arithmetic specialization of the exact decomposition: a marker
prime divides no complementary site, and its whole cofactor pool
has cleared numerator less than that prime. All subpools inherit
the same factorization, a key requirement for terminal bands. -/
theorem marker_grid_factor (U V:Finset ℕ) (p D:ℕ) [Fact p.Prime]
    (hD:0<D) (hU:∀ n∈U,∃ c:ℕ,0<c ∧ c∣D ∧ n=p*c)
    (hV:∀ n∈V,0<n ∧ ¬p∣n)
    (hbound:∑ n∈U,D/(n/p)<p) :
    (subsetValues (U∪V) (fun n=>(1:ℚ)/n)).card=
    (subsetValues U (fun n=>(1:ℚ)/n)).card*
      (subsetValues V (fun n=>(1:ℚ)/n)).card := by
  classical
  have hp:Nat.Prime p:=Fact.out
  let E:=V.lcm id
  have hE:0<E:=by
    apply Nat.pos_of_ne_zero
    simp only [E,ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun n hn=>(hV n hn).1.ne'
  have hc:E.Coprime p:=by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have h':p^1∣V.lcm id:=by simpa [E] using h
    obtain ⟨j,hj,hjd⟩:=prime_power_lcm_carrier V p 1 hp (by omega)
      (fun n hn=>(hV n hn).1) h'
    exact (hV j hj).2 (by simpa using hjd)
  have hdis:Disjoint U V:=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨c,hc0,hcd,rfl⟩:=hU n hn
    exact (hV _ hm).2 (dvd_mul_right _ _)
  apply prime_grid_subset_factor U V p D E hdis hD hE hc (fun n=>D/(n/p)) (fun n=>E/n) hbound
  · intro n hn
    obtain ⟨c,hc0,hcd,rfl⟩:=hU n hn
    rw [Nat.mul_div_cancel_left c hp.pos]
    have hq:((D/c:ℕ):ℚ)*(c:ℚ)=D:=by exact_mod_cast Nat.div_mul_cancel hcd
    have hpc:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hnq:(c:ℚ)≠0:=by exact_mod_cast hc0.ne'
    push_cast
    field_simp
    nlinarith [hq]
  · intro n hn
    have hqd:((E/n:ℕ):ℚ)*(n:ℚ)=E:=by exact_mod_cast Nat.div_mul_cancel (Finset.dvd_lcm (f:=id) hn)
    apply (div_eq_div_iff (by exact_mod_cast (hV n hn).1.ne') (by exact_mod_cast hE.ne')).2
    simpa [mul_comm] using hqd.symm
#print axioms marker_grid_factor
end Erdos287
