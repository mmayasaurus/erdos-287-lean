import CompactDyadicReserveSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- The top R dyadic layers can be removed with at most 2^R sites. -/
def dyadicTrim (A B e R:ℕ):Finset ℕ :=
  (Finset.Icc A B).filter (fun d=>2^(e-R+1)∣d)

theorem dyadic_trim_card (A B e R:ℕ) (hA:0<A) (hB:B<2^(e+1)) (hR:R≤e):
    (dyadicTrim A B e R).card≤2^R := by
  let t:=2^(e-R+1)
  have ht:0<t:=by dsimp [t];positivity
  have hprod:t*2^R=2^(e+1):=by dsimp [t];rw [←pow_add,show e-R+1+R=e+1 by omega]
  let f:ℕ→ℕ:=fun d=>d/t
  have hf:∀ d∈dyadicTrim A B e R,f d∈Finset.range (2^R):=by
    intro d hd
    have hdB: d≤B:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul ht).2 (by rw [Nat.mul_comm, hprod];omega)
  have hi: Set.InjOn f (↑(dyadicTrim A B e R):Set ℕ):=by
    intro a ha b hb he
    have hda:t∣a:=(Finset.mem_filter.mp ha).2
    have hdb:t∣b:=(Finset.mem_filter.mp hb).2
    have h1:=Nat.mul_div_cancel' hda
    have h2:=Nat.mul_div_cancel' hdb
    change a/t=b/t at he
    rw [he] at h1
    omega
  have hc:((dyadicTrim A B e R).image f).card=(dyadicTrim A B e R).card:=Finset.card_image_of_injOn hi
  rw [←hc]
  exact (Finset.card_le_card (Finset.image_subset_iff.mpr hf)).trans (by simp)

theorem dyadic_trim_divisor (A B e R d:ℕ) (hA:0<A) (hB:2^e≤B) (hB':B<2^(e+1))
    (he:0<e) (hR:R≤e) (hd:d∈Finset.Icc A B) (hn:d∉dyadicTrim A B e R):
    (2:ℤ)^R∣((evenD B/d:ℕ):ℤ) := by
  have hd0:0<d:=by have :=(Finset.mem_Icc.mp hd).1;omega
  have hnd:¬2^(e-R+1)∣d:=by
    intro h;exact hn (Finset.mem_filter.mpr ⟨hd,h⟩)
  have hfac: d.factorization 2≤e-R:=by
    by_contra! h
    exact hnd ((Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hd0.ne').mpr (by omega))
  have hdiv:d∣evenD B:=by
    by_cases hd1:d=1
    · simp [hd1]
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp hd).2⟩)
  have hv:=tiny_D_val B 2 e (by decide) he hB hB'
  have hh:(evenD B/d).factorization 2=e-d.factorization 2:=by
    rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv]
  have hq:0<evenD B/d:=Nat.div_pos (Nat.le_of_dvd (evenD_pos B) hdiv) hd0
  have h:(2:ℕ)^R∣evenD B/d:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hq.ne').mpr (by omega)
  exact_mod_cast h
#print axioms dyadic_trim_card
#print axioms dyadic_trim_divisor
end Erdos287.FreeLayerLift
