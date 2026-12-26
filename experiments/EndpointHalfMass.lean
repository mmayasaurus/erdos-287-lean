import BilateralPrimeContact
open scoped BigOperators
set_option maxHeartbeats 2000000
namespace Erdos287

/-- A sum-one set with two distinct endpoint denominators must start
at or below half of its largest denominator. No harmonic integrals
or asymptotic estimates are needed. -/
theorem reciprocal_endpoint_half (A:Finset ℕ) (a M:ℕ)
    (ha:0<a) (ham:a<M) (hA:A⊆Finset.Icc a M) (hM:M∈A)
    (hs:(∑ n∈A,(1:ℚ)/n)=1) : 2*a≤M := by
  have ha':(0:ℚ)<a:=by exact_mod_cast ha
  have hM':(0:ℚ)<M:=by exact_mod_cast (show 0<M by omega)
  have hlt:(1:ℚ)/M<1/a:=(div_lt_div_iff_of_pos_left (by norm_num : (0:ℚ)<1) hM' ha').2 (by exact_mod_cast ham)
  have hle:∀ n∈A,(1:ℚ)/n≤1/a:=by
    intro n hn
    have hna: a≤n := (Finset.mem_Icc.mp (hA hn)).1
    exact (div_le_div_iff_of_pos_left (by norm_num : (0:ℚ)<1) (by exact_mod_cast ha.trans_le hna) ha').2 (by exact_mod_cast hna)
  have hsum:(∑ n∈A,(1:ℚ)/n)<∑ n∈A,(1:ℚ)/a:=
    Finset.sum_lt_sum hle ⟨M,hM,hlt⟩
  rw [hs,Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard: A.card≤M+1-a:=by
    have hh:=Finset.card_le_card hA
    simpa [Nat.card_Icc] using hh
  have hq:(a:ℚ)<A.card:=by
    have h:= (lt_div_iff₀ ha').mp (show (1:ℚ)<(A.card:ℚ)/a by simpa [div_eq_mul_inv] using hsum)
    simpa using h
  have hia:a<A.card:=by exact_mod_cast hq
  omega

theorem sum_one_modular_pass (A:Finset ℕ) (M p:ℕ)
    (hA:∀ n∈A,0<n ∧ n≤M) (hp:p∣Nat.lcmUpto M)
    (hs:(∑ n∈A,(1:ℚ)/n)=1) :
    (∑ n∈A,Nat.lcmUpto M/n)%p=0 := by
  have hden:(0:ℚ)<Nat.lcmUpto M:=by exact_mod_cast Nat.lcmUpto_pos M
  have hh:(∑ n∈A,((Nat.lcmUpto M/n:ℕ):ℚ))=(Nat.lcmUpto M:ℚ)*(∑ n∈A,(1:ℚ)/n):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))
    have hc:((Nat.lcmUpto M/n:ℕ):ℚ)*n=Nat.lcmUpto M:=by exact_mod_cast Nat.div_mul_cancel hd
    have hn':(0:ℚ)<n:=by exact_mod_cast (hA n hn).1
    field_simp
    linarith
  rw [hs,mul_one,←Nat.cast_sum] at hh
  have hEq:(∑ n∈A,Nat.lcmUpto M/n)=Nat.lcmUpto M:=by exact_mod_cast hh
  rw [hEq]
  exact Nat.dvd_iff_mod_eq_zero.mp hp

/-- Direct finite reduction for actual reciprocal sum-one masks. The
analytic contact hypothesis is independent of the unknown smallest
denominator because every such mask starts at most at M/2. -/
theorem sum_one_bilateral_contact (A:Finset ℕ) (a M p q:ℕ)
    (ha:0<a) (ham:a<M) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hs:(∑ n∈A,(1:ℚ)/n)=1)
    (hp:p.Prime) (hq:q.Prime) (hpHalf:M<2*p)
    (hqM:q≤M) (hqh:M<q*q)
    (hcontact:(p<M ∧ q∣p+1) ∨ (p≤M ∧ q∣p-1))
    (hlog:(Real.log 4+4)*(M/q:ℕ)+Real.log (M/q:ℕ)<Real.log q) :
    False := by
  have hb:=reciprocal_endpoint_half A a M ha ham hA hg.2.1 hs
  have hap:a<p:=by omega
  have hA':∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
  have hpM:p≤M:=by rcases hcontact with h|h <;> omega
  have hc:(a≤p ∧ p<M ∧ q∣p+1) ∨ (a<p ∧ p≤M ∧ q∣p-1):=by
    rcases hcontact with h|h
    · exact Or.inl ⟨hap.le,h.1,h.2⟩
    · exact Or.inr ⟨hap,h.1,h.2⟩
  exact bilateral_log_contact A a M p q hp hq hpHalf hqM hqh hc ha hA hg hlog
    (sum_one_modular_pass A M p hA' (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.pos,hpM⟩)) hs)
    (sum_one_modular_pass A M q hA' (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hq.pos,hqM⟩)) hs)
#print axioms reciprocal_endpoint_half
#print axioms sum_one_modular_pass
#print axioms sum_one_bilateral_contact
end Erdos287
