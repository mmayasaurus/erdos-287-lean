import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
/-- For a universal common denominator D of known p-exponent e,
a nonzero cleared weight modulo p^k has divisor n carrying the
last k valuation layers. -/
theorem cleared_weight_support (D n p e k : ℕ)
    (hp : p.Prime) (hD : D≠0) (hn : n≠0) (hdiv : n∣D)
    (he : D.factorization p=e) (hk : 0 < k) (hke : k≤e) :
    (¬p^k∣D/n) ↔ p^(e-k+1)∣n := by
  have hq : D/n≠0 := by
    have h := Nat.div_mul_cancel hdiv
    intro hh
    rw [hh,zero_mul] at h
    exact hD h.symm
  have hfac : (D/n).factorization p=e-n.factorization p := by
    rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,he]
  rw [hp.pow_dvd_iff_le_factorization hq,hp.pow_dvd_iff_le_factorization hn,hfac]
  omega
#print axioms cleared_weight_support

/-- Counting multiples by quotient injection gives a finite cardinality
bound, without dependence on the number of other denominator sites. -/
theorem multiple_support_count (S : Finset ℕ) (M q : ℕ)
    (hq : 0 < q) (hS : ∀ n∈S,0 < n ∧ n≤M ∧ q∣n) :
    S.card≤M/q := by
  classical
  have him : S.image (fun n=>n/q)⊆Finset.Icc 1 (M/q) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hn0,hnM,hnd⟩ := hS n hn
    have hmul := Nat.div_mul_cancel hnd
    have hdpos : 0 < n/q := by
      change 0 < n/q
      have he : n/q≠0 := by intro hz; rw [hz,zero_mul] at hmul; omega
      exact Nat.pos_of_ne_zero he
    exact Finset.mem_Icc.mpr ⟨hdpos,Nat.div_le_div_right hnM⟩
  have hi : Set.InjOn (fun n=>n/q) ↑S := by
    intro x hx y hy he
    have hh1 := Nat.div_mul_cancel (hS x hx).2.2
    have hh2 := Nat.div_mul_cancel (hS y hy).2.2
    change x/q=y/q at he
    rw [he,hh2] at hh1
    exact hh1.symm
  have hc := Finset.card_le_card him
  rw [Finset.card_image_of_injOn hi,Nat.card_Icc] at hc
  simpa using hc
#print axioms multiple_support_count

theorem fixed_row_support_bound (S : Finset ℕ) (D M p e k : ℕ)
    (hp : p.Prime) (hD : D≠0) (he : D.factorization p=e)
    (hk : 0 < k) (hke : k≤e) (hM : M < p^(e+1))
    (hS : ∀ n∈S,0 < n ∧ n≤M ∧ n∣D) :
    (S.filter fun n=>¬p^k∣D/n).card≤p^k-1 := by
  classical
  let R := S.filter fun n=>¬p^k∣D/n
  let q := p^(e-k+1)
  have hq : 0 < q := pow_pos hp.pos _
  have hc : R.card≤M/q := multiple_support_count R M q hq (by
    intro n hn
    obtain ⟨hnS,hnr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0,hnM,hnd⟩ := hS n hnS
    exact ⟨hn0,hnM,(cleared_weight_support D n p e k hp hD (by omega) hnd he hk hke).mp hnr⟩)
  have hprod : q*p^k=p^(e+1) := by
    dsimp [q]
    rw [←pow_add,show e-k+1+k=e+1 by omega]
  have hh : M/q < p^k := (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm,hprod])
  change R.card≤_
  omega
#print axioms fixed_row_support_bound
