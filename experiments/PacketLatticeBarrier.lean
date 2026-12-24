module
public import PacketCountGrid
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287
/-- Every positive d at most b has a dyadic multiple in [a,b]
when b≥2a. -/
theorem dyadic_multiple_interval (a b d : Nat)
    (hd : 0<d) (hdb : d≤b) (hab : 2*a≤b) :
    ∃ j : Nat, a≤d*2^j ∧ d*2^j≤b := by
  by_cases h : a≤d
  · exact ⟨0,by simpa,by simpa⟩
  · have he : ∃ j : Nat,a≤d*2^j := by
      use a
      have hp : a≤2^a := by
        clear h hab
        induction a with
        | zero => simp
        | succ n ih =>
          rw [Nat.pow_succ]
          have hh : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
          omega
      exact hp.trans (by simpa using Nat.mul_le_mul_right (2^a) hd)
    let j := Nat.find he
    have hj : a≤d*2^j := Nat.find_spec he
    have hj0 : j≠0 := by
      intro hz
      simp [hz] at hj
      exact h hj
    have hjprev : d*2^(j-1)<a := by
      exact Nat.lt_of_not_ge (Nat.find_min he (by omega : j-1<j))
    have hjj : j=(j-1)+1 := by omega
    refine ⟨j,hj,?_⟩
    conv_lhs => rw [hjj,Nat.pow_succ,←Nat.mul_assoc]
    omega

/-- If d is free of prime factors above the threshold P, so is
every dyadic multiple. Thus a small smooth packet denominator
always divides a denominator outside the large-prime rows. -/
theorem smooth_packet_free_multiple (a b d P : Nat)
    (hd : 0<d) (hdb : d≤b) (hab : 2*a≤b) (hP : 2≤P)
    (hs : ∀ p : Nat, p.Prime → P<p → ¬p∣d) :
    ∃ x : Nat, a≤x ∧ x≤b ∧ d∣x ∧
      (∀ p : Nat,p.Prime → P<p → ¬p∣x) := by
  obtain ⟨j,hlo,hhi⟩ := dyadic_multiple_interval a b d hd hdb hab
  refine ⟨d*2^j,hlo,hhi, dvd_mul_right d _,?_⟩
  intro p hp hpp hx
  rcases hp.dvd_mul.mp hx with h|h
  · exact hs p hp hpp h
  · have h2 := hp.dvd_of_dvd_pow h
    have hle := Nat.le_of_dvd (by decide : 0<2) h2
    omega

/-- Consequently the lattice spacing is one whenever B includes all
non-large-prime denominators in the interval. -/
theorem smooth_packet_lattice_trivial (a b d P B : Nat)
    (hd : 0<d) (hdb : d≤b) (hab : 2*a≤b) (hP : 2≤P)
    (hs : ∀ p : Nat,p.Prime → P<p → ¬p∣d)
    (hB : ∀ x : Nat,a≤x → x≤b →
       (∀ p : Nat,p.Prime → P<p → ¬p∣x) → x∣B) :
    d / d.gcd B=1 := by
  obtain ⟨x,hl,hh,hdx,hx⟩ := smooth_packet_free_multiple a b d P hd hdb hab hP hs
  have h := dvd_trans hdx (hB x hl hh hx)
  rw [Nat.gcd_eq_left h,Nat.div_self hd]
#print axioms dyadic_multiple_interval
#print axioms smooth_packet_free_multiple
#print axioms smooth_packet_lattice_trivial
end Erdos287
