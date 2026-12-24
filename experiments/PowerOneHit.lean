module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- One primality test suffices to build an adjacent pair
of large prime-power carriers. The prime-power modulus can
be enormous while the underlying prime is comparatively small. -/
theorem single_prime_power_pair (p k c q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hk : 0<k) (_hc : 0<c)
    (he : q=c*p^k+1) :
    p^k ∣ q-1 ∧ p.Coprime q ∧ 1<q ∧ 1<p^k := by
  have h1 : q-1=c*p^k := by omega
  have hdiv : p^k ∣ q-1 := by rw [h1];exact Nat.dvd_mul_left _ _
  have hpn : ¬ p∣q := by
    intro hd
    have h := Nat.dvd_prime hq |>.mp hd
    rcases h with h|h
    · exact hp.ne_one h
    · have hh : p∣q-1 := dvd_trans (by simpa using (pow_dvd_pow p (by omega : 1≤k))) hdiv
      rw [h] at hh
      have hq2 := hq.one_lt
      have hg := Nat.le_of_dvd (by omega : 0<q-1) hh
      omega
  exact ⟨hdiv,hp.coprime_iff_not_dvd.mpr hpn,hq.one_lt,one_lt_pow₀ hp.one_lt hk.ne'⟩

/-- A high prime power in a positive denominator is excluded
when the entire weighted cofactor budget is smaller than p. -/
theorem prime_power_row_budget (p W : ℕ) (w : List ℕ)
    (hpos : ∀ a∈w,0<a) (hcap : w.sum≤W) (hW : W<p)
    (hmod : p∣w.sum) : w=[] := by
  by_contra hne
  cases w with
  | nil => exact hne rfl
  | cons a w =>
    have ha := hpos a (by simp)
    have hs : 0<(a::w).sum := by simp;omega
    exact (not_le_of_gt (hcap.trans_lt hW)) (Nat.le_of_dvd hs hmod)

#print axioms single_prime_power_pair
#print axioms prime_power_row_budget
end Erdos287

namespace Erdos287
/-- An exact elementary improvement over the harmonic numerator
bound: using the actual least common multiple, instead of
C factorial or C times the LCM, permits more candidate cofactors. -/
theorem cofactor_budget_exact (p D C : ℕ)
    (hD : 0<D) (hdiv : ∀ i∈Finset.Icc 1 C,i∣D)
    (hW : (∑ i ∈ Finset.Icc 1 C, D/i)<p)
    (S : Finset ℕ) (hS : S⊆Finset.Icc 1 C)
    (hmod : p∣∑ i∈S,D/i) : S=∅ := by
  classical
  by_contra hne
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hpos : 0<D/i := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd hD (hdiv i (hS hi))
    · exact (Finset.mem_Icc.mp (hS hi)).1
  have h1 := Finset.single_le_sum (f:=fun j : ℕ=>D/j) (fun j hj=>Nat.zero_le _) hi
  have hsum : 0<∑ i∈S,D/i := hpos.trans_le h1
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hS (fun j hj hn=>Nat.zero_le (D/j))
  exact (not_le_of_gt (h2.trans_lt hW)) (Nat.le_of_dvd hsum hmod)

#print axioms cofactor_budget_exact
end Erdos287

namespace Erdos287
/-- One known prime power in n-1 gives a Pocklington criterion
in terms of modular witnesses at each hypothetical prime divisor.
The argument only uses the order of a nonzero field element. -/
theorem prime_power_order_bound (p k n a : ℕ)
    (hp : p.Prime) (hk : 0<k)
    (hdiv : p^k ∣ n-1) (hn : 1<n)
    (hpow : (p^k)^2 > n)
    (hF : ∀ r : ℕ, r.Prime → r∣n →
      (a:ZMod r)^(n-1)=1 ∧ (a:ZMod r)^((n-1)/p) ≠ 1) :
    n.Prime := by
  by_contra hnp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r∣n := Nat.minFac_dvd n
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨h1,h2⟩ := hF r hr hrd
  have ha : (a:ZMod r)≠0 := by
    intro h
    rw [h,zero_pow (by omega : n-1≠0)] at h1
    exact zero_ne_one h1
  let d := orderOf (a:ZMod r)
  have hd : d∣n-1 := orderOf_dvd_of_pow_eq_one h1
  have hnr : ¬d∣(n-1)/p := fun h => h2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hdp : p^k∣d := by
    obtain ⟨t,ht⟩ := hd
    by_contra hbad
    have htpos : t≠0 := by intro h;rw [h,mul_zero] at ht;omega
    have hdpos : d≠0 := by intro h;rw [h,zero_mul] at ht;omega
    have hfac := hp.pow_dvd_iff_le_factorization (by omega : n-1≠0) |>.mp hdiv
    rw [ht,Nat.factorization_mul hdpos htpos,add_apply] at hfac
    have hl : d.factorization p < k := by
      by_contra h
      exact hbad ((hp.pow_dvd_iff_le_factorization hdpos).mpr (by omega))
    have htp : p∣t := by simpa using ((hp.pow_dvd_iff_le_factorization htpos).mpr (by omega : 1≤t.factorization p))
    obtain ⟨u,hu⟩ := htp
    apply hnr
    use u
    rw [ht,hu,←Nat.mul_assoc,Nat.mul_comm d p,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have hdr : d∣r-1 := ZMod.orderOf_dvd_card_sub_one ha
  have hsmall := Nat.le_of_dvd (by have := hr.one_lt;omega : 0<r-1) (hdp.trans hdr)
  have hmin := Nat.minFac_sq_le_self (by omega : 0<n) hnp
  change r^2≤n at hmin
  nlinarith [Nat.mul_le_mul (show p^k≤r by omega) (show p^k≤r by omega)]

#print axioms prime_power_order_bound
end Erdos287

namespace Erdos287
/-- Concrete Pocklington-friendly certificate with modular
exponentiation and gcd computed in the natural numbers. -/
theorem prime_power_pocklington (p k n a : ℕ)
    (hp : p.Prime) (hk : 0<k)
    (hdiv : p^k ∣ n-1) (hn : 1<n)
    (hpow : (p^k)^2 > n)
    (hF : a^(n-1)%n=1)
    (hG : (a^((n-1)/p)%n+n-1).Coprime n) :
    n.Prime := by
  apply prime_power_order_bound p k n a hp hk hdiv hn hpow
  intro r hr hrd
  constructor
  · rw [← Nat.cast_pow]
    have hcast : ((1:ℕ):ZMod r)=1 := Nat.cast_one
    rw [←hcast]
    apply (ZMod.natCast_eq_natCast_iff' _ 1 _).mpr
    rw [← Nat.mod_mod_of_dvd _ hrd,hF]
  · intro h
    rw [← Nat.cast_pow] at h
    have hcast : ((1:ℕ):ZMod r)=1 := Nat.cast_one
    rw [←hcast] at h
    have hres : (a^((n-1)/p))%r=1%r := (ZMod.natCast_eq_natCast_iff' _ 1 _).mp h
    have hrem : (a^((n-1)/p)%n)%r=1 := by
      rw [Nat.mod_mod_of_dvd _ hrd,hres,Nat.mod_eq_of_lt hr.one_lt]
    have hnmod : n%r=0 := Nat.mod_eq_zero_of_dvd hrd
    have hrdiv : r∣a^((n-1)/p)%n+n-1 := by
      have hm : Nat.ModEq r (a^((n-1)/p)%n+n) 1 := by
        change (a^((n-1)/p)%n+n)%r=1%r
        rw [Nat.add_mod,hrem,hnmod,add_zero]
      have hs := Nat.ModEq.sub (by omega : 1≤a^((n-1)/p)%n+n) (by decide : 1≤1) hm (Nat.ModEq.refl 1)
      exact Nat.modEq_zero_iff_dvd.mp (by simpa using hs)
    have hg := Nat.dvd_gcd hrdiv hrd
    rw [show (a^((n-1)/p)%n+n-1).gcd n=1 from hG] at hg
    exact hr.ne_one (Nat.dvd_one.mp hg)

#print axioms prime_power_pocklington
end Erdos287

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def oneHitP : ℕ := 511453
def oneHitH : ℕ := oneHitP^575
def oneHitN : ℕ := 4*oneHitH
def oneHitQ : ℕ := oneHitN+1
def oneHitU : ℕ := 13590*(oneHitN/5000)
theorem oneHitP_prime : oneHitP.Prime := by norm_num [oneHitP]
theorem prime_power_pocklington_fast (p k n a : ℕ)
    (hp : p.Prime) (hk : 0<k) (hdiv : p^k ∣ n-1) (hn : 1<n)
    (hpow : (p^k)^2 > n)
    (hF : Nat.powMod a (n-1) n=1)
    (hG : (Nat.powMod a ((n-1)/p) n+n-1).Coprime n) : n.Prime := by
  rw [Nat.powMod_def] at hF hG
  exact prime_power_pocklington p k n a hp hk hdiv hn hpow hF hG

theorem oneHitQ_prime : oneHitQ.Prime := by
  exact prime_power_pocklington_fast oneHitP 575 oneHitQ 2 oneHitP_prime
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms prime_power_pocklington_fast
#print axioms oneHitP_prime
#print axioms oneHitQ_prime
end Erdos287
