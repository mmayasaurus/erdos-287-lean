module
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- Doubling a positive starting cofactor eventually enters (a,2a]
if the starting value is at most a; otherwise it already exceeds a. -/
theorem doubling_above (a m : ℕ) (hm : 0<m) :
    ∃ k : ℕ,a<m*2^k ∧ m*2^k≤max m (2*a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih=>
    by_cases h : a<m
    · exact ⟨0,by simpa,by simpa using (le_max_left m (2*a))⟩
    · have ha : m≤a := by omega
      have hap : 0<a := by omega
      have hhalf : a/2<a := by omega
      obtain ⟨k,hlo,hhi⟩ := ih (a/2) hhalf
      refine ⟨k+1,?_,?_⟩
      · rw [pow_succ,←mul_assoc]
        omega
      · rw [pow_succ,←mul_assoc]
        have hh : m*2^k≤a := hhi.trans (max_le ha (by omega))
        have he : m*2^k*2≤2*a := by omega
        exact he.trans (le_max_right _ _)

/-- Interior smooth multiple for any sufficiently small cofactor.
The condition on prime divisors is the definition of smoothness. -/
theorem smooth_interior_multiple (a b m P : ℕ)
    (ha : 0<a) (hm : 0<m) (hmb : m<b) (hab : 2*a<b)
    (hp2 : 2≤P) (hmp : m≤P) :
    ∃ d : ℕ,a<d∧d<b∧m∣d∧∀ p:ℕ,p.Prime→p∣d→p≤P := by
  obtain ⟨k,hlo,hhi⟩ := doubling_above a m hm
  refine ⟨m*2^k,hlo,lt_of_le_of_lt hhi (max_lt hmb hab),dvd_mul_right _ _,?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact (Nat.le_of_dvd hm h).trans hmp
  · have h2 : p∣2 := hp.dvd_of_dvd_pow h
    exact (Nat.le_of_dvd (by decide) h2).trans hp2

/-- In the high-prime region p^2>b, the cofactor m of pm≤b lies
strictly below p and is at most a smoothness threshold P when P bounds m.
Each such cofactor therefore divides a strictly interior smooth candidate. -/
theorem high_prime_cofactor_small (b p m : ℕ) (hp : 0<p)
    (hpm : p*m≤b) (hsq : b<p*p) : m<p := by
  by_contra! h
  have hmul : p*p≤p*m := Nat.mul_le_mul_left p h
  omega
#print axioms doubling_above
#print axioms smooth_interior_multiple
#print axioms high_prime_cofactor_small
end Erdos287

namespace Erdos287
/-- Squared smoothness threshold version: all cofactors of p>P with
b≤P² lie below P. The interior multiple can be constructed without
computing any LCM. -/
theorem high_prime_interior_smooth (a b p m P : ℕ)
    (ha : 0<a) (hm : 0<m) (hab : 2*a<b)
    (hP : 2≤P) (hp : P<p) (hpm : p*m≤b) (hsq : b≤P*P) :
    ∃ d : ℕ,a<d∧d<b∧m∣d∧∀ q : ℕ,q.Prime→q∣d→q≤P := by
  have hmP : m≤P := by
    by_contra! h
    have h1 : P*m<p*m := Nat.mul_lt_mul_of_pos_right hp hm
    have h2 : P*P≤P*m := Nat.mul_le_mul_left P (by omega)
    omega
  have hmb : m<b := by
    have h1 : 1*m<p*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
    omega
  exact smooth_interior_multiple a b m P ha hm hmb hab hP hmP

/-- Any number divisible by all strictly interior smooth candidates
is divisible by every high-prime cofactor. Hence denominator-grid
compatibility of the complement alone cannot eliminate these cofactors. -/
theorem smooth_cover_absorbs_cofactor (a b p m P D : ℕ)
    (ha : 0<a) (hm : 0<m) (hab : 2*a<b)
    (hP : 2≤P) (hp : P<p) (hpm : p*m≤b) (hsq : b≤P*P)
    (hD : ∀ d, a<d→d<b→(∀ q : ℕ,q.Prime→q∣d→q≤P)→d∣D) :
    m∣D := by
  obtain ⟨d,hl,hu,hd,hs⟩ := high_prime_interior_smooth a b p m P ha hm hab hP hp hpm hsq
  exact dvd_trans hd (hD d hl hu hs)
#print axioms high_prime_interior_smooth
#print axioms smooth_cover_absorbs_cofactor
end Erdos287
