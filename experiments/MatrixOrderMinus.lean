module
public import GeneralPowerWindow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
@[expose] public section
namespace Erdos287
open Matrix
set_option maxHeartbeats 0
/-- An odd prime-power order in SL(2,F_r) must divide one
of r-1, r, r+1, since consecutive factors share no odd prime. -/
theorem odd_power_dvd_three_consecutive (p k r : Nat)
    (hp : p.Prime) (hp3 : 2 < p) (hr : 1 < r)
    (h : p^k ∣ (r-1)*r*(r+1)) :
    p^k ∣ r-1 ∨ p^k ∣ r ∨ p^k ∣ r+1 := by
  have hne1 : r-1 ≠ 0 := by omega
  have hne2 : r ≠ 0 := by omega
  have hne3 : r+1 ≠ 0 := by omega
  have hf := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)).mp h
  rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3, Nat.factorization_mul hne1 hne2, add_apply, add_apply] at hf
  have aux (a b : Nat) (ha : a≠0) (hb : b≠0) (hd : b=a+1 ∨ b=a+2) :
      a.factorization p=0 ∨ b.factorization p=0 := by
    by_contra hh
    push_neg at hh
    have hpa : p∣a := by simpa using (hp.pow_dvd_iff_le_factorization ha).mpr (show 1≤a.factorization p by omega)
    have hpb : p∣b := by simpa using (hp.pow_dvd_iff_le_factorization hb).mpr (show 1≤b.factorization p by omega)
    have hpd := Nat.dvd_sub hpb hpa
    rcases hd with hd|hd <;> have hle := Nat.le_of_dvd (show 0<b-a by omega) hpd <;> omega
  have h12 := aux (r-1) r hne1 hne2 (Or.inl (by omega))
  have h23 := aux r (r+1) hne2 hne3 (Or.inl (by omega))
  have h13 := aux (r-1) (r+1) hne1 hne3 (Or.inr (by omega))
  rw [hp.pow_dvd_iff_le_factorization hne1, hp.pow_dvd_iff_le_factorization hne2,
    hp.pow_dvd_iff_le_factorization hne3]
  omega

theorem sl2_card_prime (r : Nat) (hr : r.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod r)) = (r-1)*r*(r+1) := by
  letI : Fact r.Prime := ⟨hr⟩
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have h1 : r^2-1=(r-1)*(r+1) := by
    have := hr.one_lt
    have h : r^2 = (r-1)*(r+1)+1 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
      simp [Nat.succ_eq_add_one]; ring
    omega
  have h2 : r^2-r=(r-1)*r := by rw [Nat.sub_mul]; ring
  rw [h1,h2]
  have he : (r-1)*(r+1)*((r-1)*r) = ((r-1)*r*(r+1))*(r-1) := by ring
  rw [he,Nat.mul_div_cancel _ (by have := hr.one_lt; omega : 0<r-1)]

/-- A large prime-power order in a determinant-one matrix over
every prime divisor field gives a primality criterion for n.
In particular it applies when the large factor divides n+1,
not just n-1. -/
theorem matrix_prime_power_order_bound (p k n E : Nat)
    (hp : p.Prime) (hp3 : 2<p) (hk : 0<k) (hn : 1<n)
    (hdiv : p^k ∣ E) (hE : 0<E)
    (hpow : (p^k-1)^2 > n)
    (hw : ∀ r : Nat, r.Prime → r∣n →
      ∃ A : SpecialLinearGroup (Fin 2) (ZMod r),
        A^E=1 ∧ A^(E/p)≠1) : n.Prime := by
  by_contra hnp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r∣n := Nat.minFac_dvd n
  obtain ⟨A,h1,h2⟩ := hw r hr hrd
  let d := orderOf A
  have hd : d∣E := orderOf_dvd_of_pow_eq_one h1
  have hnr : ¬d∣E/p := fun h => h2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hdp : p^k∣d := by
    obtain ⟨t,ht⟩ := hd
    by_contra hbad
    have htpos : t≠0 := by intro h;rw [h,mul_zero] at ht;omega
    have hdpos : d≠0 := by intro h;rw [h,zero_mul] at ht;omega
    have hfac := (hp.pow_dvd_iff_le_factorization hE.ne').mp hdiv
    rw [ht,Nat.factorization_mul hdpos htpos,add_apply] at hfac
    have hl : d.factorization p < k := by
      by_contra h
      exact hbad ((hp.pow_dvd_iff_le_factorization hdpos).mpr (by omega))
    have htp : p∣t := by simpa using ((hp.pow_dvd_iff_le_factorization htpos).mpr (by omega : 1≤t.factorization p))
    obtain ⟨u,hu⟩ := htp
    apply hnr
    use u
    rw [ht,hu,←Nat.mul_assoc,Nat.mul_comm d p,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have hcard := orderOf_dvd_natCard A
  rw [sl2_card_prime r hr] at hcard
  have hx := odd_power_dvd_three_consecutive p k r hp hp3 hr.one_lt (hdp.trans hcard)
  have hsmall : p^k-1 ≤ r := by
    rcases hx with h|h|h
    · have := Nat.le_of_dvd (by have := hr.one_lt; omega : 0<r-1) h
      omega
    · have := Nat.le_of_dvd hr.pos h
      omega
    · have := Nat.le_of_dvd (by omega : 0<r+1) h
      omega
  have hmin := Nat.minFac_sq_le_self (by omega : 0<n) hnp
  change r^2≤n at hmin
  have := Nat.mul_le_mul hsmall hsmall
  nlinarith

/-- Concrete certificate: a determinant-one matrix modulo n has
power E equal to the identity, and one off-diagonal entry of
power E/p is coprime to n. Reduction to every prime divisor
keeps that entry nonzero. -/
theorem matrix_pocklington (p k n E : Nat)
    (hp : p.Prime) (hp3 : 2<p) (hk : 0<k) (hn : 1<n)
    (hdiv : p^k ∣ E) (hE : 0<E)
    (hpow : (p^k-1)^2 > n)
    (A : SpecialLinearGroup (Fin 2) (ZMod n))
    (ha : A^E=1)
    (hc : Nat.Coprime (((A^(E/p)).val 0 1).val) n) : n.Prime := by
  apply matrix_prime_power_order_bound p k n E hp hp3 hk hn hdiv hE hpow
  intro r hr hrd
  let f := ZMod.castHom hrd (ZMod r)
  let g := SpecialLinearGroup.map (n:=Fin 2) f
  refine ⟨g A, ?_, ?_⟩
  · rw [←map_pow,ha,map_one]
  · intro he
    rw [←map_pow] at he
    have he' : f ((A^(E/p)).val 0 1)=0 := by
      have hval := congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod r) => B.val 0 1) he
      simpa [g,SpecialLinearGroup.map,Matrix.one_apply] using hval
    letI : NeZero n := ⟨by omega⟩
    have hrdiv : r∣((A^(E/p)).val 0 1).val := by
      rw [show f ((A^(E/p)).val 0 1) = ((((A^(E/p)).val 0 1).val : Nat) : ZMod r) by
        dsimp only [f]; rw [ZMod.castHom_apply,ZMod.cast_eq_val]] at he'
      exact (ZMod.natCast_eq_zero_iff _ _).mp he'
    have hh := Nat.dvd_gcd hrdiv hrd
    rw [hc.gcd_eq_one] at hh
    exact hr.ne_one (Nat.dvd_one.mp hh)

#print axioms matrix_pocklington
#print axioms matrix_prime_power_order_bound
#print axioms odd_power_dvd_three_consecutive
#print axioms sl2_card_prime
end Erdos287
