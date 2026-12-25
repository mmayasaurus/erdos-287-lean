import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
/-! Two high effective prime-power rows can share at most two adjacent switches.
The argument works with arbitrary coprime effective powers P,Q. -/
theorem cross_contact_unique (P Q M d e : ℕ)
    (hc : P.Coprime Q) (hpq : M < P*Q)
    (hd : d ≤ M) (he : e ≤ M)
    (hpd : P ∣ d) (hpe : P ∣ e)
    (hqd : Q ∣ d+1) (hqe : Q ∣ e+1) : d=e := by
  have hp : d ≡ e [MOD P] := (Nat.modEq_zero_iff_dvd.mpr hpd).trans
    (Nat.modEq_zero_iff_dvd.mpr hpe).symm
  have hq1 : d+1 ≡ e+1 [MOD Q] := (Nat.modEq_zero_iff_dvd.mpr hqd).trans
    (Nat.modEq_zero_iff_dvd.mpr hqe).symm
  have hq : d ≡ e [MOD Q] := Nat.ModEq.add_right_cancel' 1 hq1
  have hpq' : d ≡ e [MOD P*Q] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hp,hq⟩
  unfold Nat.ModEq at hpq'
  rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt hd hpq), Nat.mod_eq_of_lt (lt_of_le_of_lt he hpq)] at hpq'

theorem high_row_only_cross (P Q M d : ℕ) (hc : P.Coprime Q)
    (hpq : M < P*Q) (hd : 0<d) (hdb : d+1 ≤ M)
    (hp : P ∣ d ∨ P ∣ d+1) (hq : Q ∣ d ∨ Q ∣ d+1) :
    (P ∣ d ∧ Q ∣ d+1) ∨ (Q ∣ d ∧ P ∣ d+1) := by
  rcases hp with hpd|hpd <;> rcases hq with hqd|hqd
  · have h := hc.mul_dvd_of_dvd_of_dvd hpd hqd
    have := Nat.le_of_dvd hd h
    omega
  · exact Or.inl ⟨hpd,hqd⟩
  · exact Or.inr ⟨hqd,hpd⟩
  · have h := hc.mul_dvd_of_dvd_of_dvd hpd hqd
    have := Nat.le_of_dvd (by omega : 0<d+1) h
    omega
theorem high_row_no_three (P Q M d e f : ℕ)
    (hc : P.Coprime Q) (hpq : M < P*Q)
    (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hdb : d+1≤M) (heb : e+1≤M) (hfb : f+1≤M)
    (hdp : P∣d ∨ P∣d+1) (hdq : Q∣d ∨ Q∣d+1)
    (hep : P∣e ∨ P∣e+1) (heq : Q∣e ∨ Q∣e+1)
    (hfp : P∣f ∨ P∣f+1) (hfq : Q∣f ∨ Q∣f+1) :
    d=e ∨ d=f ∨ e=f := by
  have D := high_row_only_cross P Q M d hc hpq hd hdb hdp hdq
  have E := high_row_only_cross P Q M e hc hpq he heb hep heq
  have F := high_row_only_cross P Q M f hc hpq hf hfb hfp hfq
  have hqp : M < Q*P := by simpa [Nat.mul_comm] using hpq
  rcases D with D|D <;> rcases E with E|E <;> rcases F with F|F
  all_goals first
    | exact Or.inl (cross_contact_unique P Q M d e hc hpq (by omega) (by omega) D.1 E.1 D.2 E.2)
    | exact Or.inl (cross_contact_unique Q P M d e hc.symm hqp (by omega) (by omega) D.1 E.1 D.2 E.2)
    | exact Or.inr (Or.inl (cross_contact_unique P Q M d f hc hpq (by omega) (by omega) D.1 F.1 D.2 F.2))
    | exact Or.inr (Or.inl (cross_contact_unique Q P M d f hc.symm hqp (by omega) (by omega) D.1 F.1 D.2 F.2))
    | exact Or.inr (Or.inr (cross_contact_unique P Q M e f hc hpq (by omega) (by omega) E.1 F.1 E.2 F.2))
    | exact Or.inr (Or.inr (cross_contact_unique Q P M e f hc.symm hqp (by omega) (by omega) E.1 F.1 E.2 F.2))
#print axioms high_row_no_three

/-- Two contacts in the opposite CRT classes are complementary about one
period, so when the product exceeds twice the upper endpoint even a second
contact is impossible. -/
theorem opposite_contact_sum (P Q M d e : ℕ)
    (hc : P.Coprime Q) (hpq : M < P*Q)
    (hd : 0<d) (he : 0<e) (hdb : d+1≤M) (heb : e+1≤M)
    (hpd : P∣d) (hqd : Q∣d+1)
    (hqe : Q∣e) (hpe : P∣e+1) :
    d+e+1=P*Q := by
  have hp : P∣d+e+1 := by
    simpa [Nat.add_assoc] using dvd_add hpd hpe
  have hq : Q∣d+e+1 := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using dvd_add hqe hqd
  obtain ⟨t,ht⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  have ht0 : t≠0 := by
    intro h
    simp [h] at ht
  by_contra hne
  have ht2 : 2≤t := by
    by_contra! hn
    have ht1 : t=1 := by omega
    simp [ht1] at ht
    exact hne ht
  have hmul := Nat.mul_le_mul_left (P*Q) ht2
  omega
theorem high_row_at_most_one (P Q M d e : ℕ)
    (hc : P.Coprime Q) (hpq : 2*M < P*Q)
    (hd : 0<d) (he : 0<e) (hdb : d+1≤M) (heb : e+1≤M)
    (hdp : P∣d ∨ P∣d+1) (hdq : Q∣d ∨ Q∣d+1)
    (hep : P∣e ∨ P∣e+1) (heq : Q∣e ∨ Q∣e+1) : d=e := by
  have hbig : M<P*Q := by omega
  have D := high_row_only_cross P Q M d hc hbig hd hdb hdp hdq
  have E := high_row_only_cross P Q M e hc hbig he heb hep heq
  have hqp : M<Q*P := by simpa [Nat.mul_comm] using hbig
  rcases D with D|D <;> rcases E with E|E
  · exact cross_contact_unique P Q M d e hc hbig (by omega) (by omega) D.1 E.1 D.2 E.2
  · have := opposite_contact_sum P Q M d e hc hbig hd he hdb heb D.1 D.2 E.1 E.2
    omega
  · have := opposite_contact_sum P Q M e d hc hbig he hd heb hdb E.1 E.2 D.1 D.2
    omega
  · exact cross_contact_unique Q P M d e hc.symm hqp (by omega) (by omega) D.1 E.1 D.2 E.2
#print axioms high_row_at_most_one
/-- Any adjacent switch can contact at most two pairwise high, coprime
effective powers. -/
theorem no_three_high_rows_at_switch (P Q R M d : ℕ)
    (hpq : P.Coprime Q) (hpr : P.Coprime R) (hqr : Q.Coprime R)
    (hpqb : M<P*Q) (hprb : M<P*R) (hqrb : M<Q*R)
    (hd : 0<d) (hdb : d+1≤M)
    (hp : P∣d ∨ P∣d+1) (hq : Q∣d ∨ Q∣d+1) (hr : R∣d ∨ R∣d+1) :
    False := by
  have conflict (A B : ℕ) (hc : A.Coprime B) (hbig : M<A*B)
      (n : ℕ) (hn : 0<n) (hnb : n≤M) (ha : A∣n) (hb : B∣n) : False := by
    have := Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd ha hb)
    omega
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> rcases hr with hr|hr
  all_goals first
    | exact conflict P Q hpq hpqb d hd (by omega) hp hq
    | exact conflict P R hpr hprb d hd (by omega) hp hr
    | exact conflict Q R hqr hqrb d hd (by omega) hq hr
    | exact conflict P Q hpq hpqb (d+1) (by omega) hdb hp hq
    | exact conflict P R hpr hprb (d+1) (by omega) hdb hp hr
    | exact conflict Q R hqr hqrb (d+1) (by omega) hdb hq hr
#print axioms no_three_high_rows_at_switch
