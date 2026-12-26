import JointFixedPrimeIff
open scoped BigOperators
namespace Erdos287

/-- Choose the least positive high-power cutoff automatically.
The large-scale bounds ensure a suitable power exists for
every watched prime. -/
theorem joint_cutoff_exists (P:Finset ℕ) (M K:ℕ)
    (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hK:K=(64*(∏ p∈P,p)*P.card)^2)
    (hMK:16*P.card*K*(∏ p∈P,p)≤M) :
    ∃ h:ℕ→ℕ,∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧
      M≤K*p^h p ∧ ∀ j<h p,K*p^j<M := by
  classical
  let C:=∏ p∈P,p
  have hr:0<P.card:=Finset.card_pos.mpr hPne
  have hC:0<C:=Finset.prod_pos (fun p hp=>(hP p hp).pos)
  have hK0:0<K:=by rw [hK];positivity
  have hKlt:K<M:=by
    have hR:1≤P.card:=hr
    have hC1:1≤C:=hC
    have h1:K<16*P.card*K*C:=by
      have h2:16*K≤16*P.card*K*C:=by
        have hh:=Nat.mul_le_mul (Nat.mul_le_mul_left 16 hR) (Nat.mul_le_mul_left K hC1)
        simpa [Nat.mul_assoc] using hh
      omega
    exact h1.trans_le hMK
  have hKp:∀ p∈P,p≤K:=by
    intro p hp
    have hd:p∣C:=Finset.dvd_prod_of_mem (fun p=>p) hp
    have hle:=Nat.le_of_dvd hC hd
    have hC0:1≤C:=by omega
    have h1:C≤64*C*P.card:=by nlinarith
    have h2:C≤(64*C*P.card)^2:=by nlinarith
    exact hle.trans (by simpa [C,hK] using h2)
  have hex (p:ℕ) (hp:p∈P):∃ j:ℕ,M≤K*p^j:=by
    let e:=Nat.log p M
    have ht:=Nat.lt_pow_succ_log_self (hP p hp).one_lt M
    rw [pow_succ] at ht
    have hh:p^e*p≤K*p^e:=by rw [Nat.mul_comm (p^e)];exact Nat.mul_le_mul_right _ (hKp p hp)
    exact ⟨e,ht.le.trans hh⟩
  let h:=fun p:ℕ=>if hp:p∈P then Nat.find (hex p hp) else 0
  refine ⟨h,?_⟩
  intro p hp
  have hm:M≤K*p^h p:=by simpa [h,hp] using Nat.find_spec (hex p hp)
  have hmin:∀ j<h p,K*p^j<M:=by
    intro j hj
    have hj':j<Nat.find (hex p hp):=by simpa [h,hp] using hj
    exact lt_of_not_ge (Nat.find_min (hex p hp) hj')
  have hpos:1≤h p:=by
    by_contra! h0
    have he:h p=0:=by omega
    rw [he,pow_zero,mul_one] at hm
    omega
  have hle:h p≤Nat.log p M:=by
    by_contra! hh
    have h1:=hmin (Nat.log p M) hh
    have ht:=Nat.lt_pow_succ_log_self (hP p hp).one_lt M
    rw [pow_succ] at ht
    have h2:p^Nat.log p M*p≤K*p^Nat.log p M:=by
      rw [Nat.mul_comm (p^Nat.log p M)]
      exact Nat.mul_le_mul_right _ (hKp p hp)
    omega
  exact ⟨hP p hp,hpos,hle,hm,hmin⟩

/-- Actual high-support candidate count is bounded by rK. -/
theorem joint_cutoff_card (P:Finset ℕ) (a M K:ℕ) (h:ℕ→ℕ)
    (ha:0<a) (hP:∀ p∈P,p.Prime ∧ M≤K*p^h p) :
    (highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)).card≤P.card*K := by
  apply high_carrier_support_card _ P (fun p=>p^h p) M K
  · intro n hn
    have hh:=Finset.mem_Icc.mp hn
    exact ⟨ha.trans_le hh.1,hh.2⟩
  · intro p hp
    have hp0:0<p^h p:=pow_pos (hP p hp).1.pos _
    refine ⟨hp0,?_⟩
    apply (Nat.div_le_iff_le_mul_add_pred hp0).2
    have hh: M≤p^h p*K:=by simpa [Nat.mul_comm] using (hP p hp).2
    omega

/-- Unconditional large-scale finite equivalence for a given
finite prime set. The high-support size bound is independent
of M. This still tests only the watched set, not all primes
or exact reciprocal sum one. -/
theorem joint_fixed_prime_bounded_test (P:Finset ℕ) (a M K:ℕ)
    (ha:0<a) (hwide:2*a<M) (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hK:K=(64*(∏ p∈P,p)*P.card)^2)
    (hMK:16*P.card*K*(∏ p∈P,p)≤M) :
    ∃ h:ℕ→ℕ,
      let I:=Finset.Icc a M
      let H:=highCarrierSupport I P (fun p=>p^h p)
      H.card≤P.card*K ∧
      ((∃ A⊆I,gapSafe A a M ∧ ∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ↔
       (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
        ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n)) := by
  obtain ⟨h,hh⟩:=joint_cutoff_exists P M K hP hPne hK hMK
  exact ⟨h,joint_cutoff_card P a M K h ha (fun p hp=>⟨(hh p hp).1,(hh p hp).2.2.2.1⟩),
    joint_fixed_prime_iff P h a M K ha hwide hh hK hMK⟩
#print axioms joint_cutoff_exists
#print axioms joint_cutoff_card
#print axioms joint_fixed_prime_bounded_test
end Erdos287
