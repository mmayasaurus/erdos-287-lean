module
public import Mathlib.Tactic
public import Mathlib.Data.List.Sublists
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- For endpoint 18, reduction modulo 3 forces the other highest
3-adic site, 9. Modulo 7 then forbids 7 and14; the gap rule forces
6 and15. Full modulo 9 rules out both possibilities at 12. -/
theorem triadic_carry_contact_excluded (x3 x6 x7 x9 x12 x14 x15 x18 : ℕ)
    (h3 : x3=1) (h18 : x18=1)
    (hb6 : x6≤1) (hb7 : x7≤1) (hb9 : x9≤1) (hb12 : x12≤1)
    (hb14 : x14≤1) (hb15 : x15≤1)
    (hg1 : 1≤x6+x7) (hg2 : 1≤x14+x15)
    (hm7 : (5*x7+6*x14)%7=0)
    (hm9 : (6*x3+3*x6+2*x9+6*x12+3*x15+x18)%9=0) : False := by
  have hzero : x7=0 ∧ x14=0 := by
    clear * - hb7 hb14 hm7
    interval_cases x7 <;> interval_cases x14 <;> norm_num at *
  obtain ⟨hz7,hz14⟩ := hzero
  have h6 : x6=1 := by omega
  have h15 : x15=1 := by omega
  rw [h3,h18,h6,h15] at hm9
  clear * - hb9 hb12 hm9
  interval_cases x9 <;> interval_cases x12 <;> norm_num at *

def triadicFixturePath (xs : List ℕ) : Bool :=
  xs.head? == some 3 && xs.getLast? == some 18 &&
    ((xs.zip xs.tail).all (fun p => p.1 < p.2 && p.2 ≤ p.1+2))
def triadicFixtureNumer (xs : List ℕ) : ℕ := (xs.map (fun d => 12252240/d)).sum

theorem triadic_carry_witnesses :
    triadicFixturePath [3,4,5,6,7,8,9,10,11,12,13,14,16,17,18] = true ∧
    triadicFixtureNumer [3,4,5,6,7,8,9,10,11,12,13,14,16,17,18]%9=0 ∧
    triadicFixturePath [3,4,5,6,8,9,10,11,12,13,15,16,17,18] = true ∧
    triadicFixtureNumer [3,4,5,6,8,9,10,11,12,13,15,16,17,18]%21=0 := by decide +kernel

/-- All five exact highest-two-layer masks for M=2*3^k. -/
theorem triadic_six_mask (a b c d e f : ℕ)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f=1)
    (h : (60*a+30*b+20*c+15*d+12*e+10*f)%9=0) :
    c=1 ∧
    ((a=1 ∧ b=0 ∧ d=0 ∧ e=0) ∨
     (a=0 ∧ b=0 ∧ d=1 ∧ e=0) ∨
     (a=1 ∧ b=1 ∧ d=1 ∧ e=0) ∨
     (a=0 ∧ b=1 ∧ d=0 ∧ e=1) ∨
     (a=1 ∧ b=0 ∧ d=1 ∧ e=1)) := by omega

theorem triadic_six_forced (a b c d e f : ℕ)
    (ha : a=0) (hb : b=0) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f=1)
    (h : (60*a+30*b+20*c+15*d+12*e+10*f)%9=0) :
    c=1 ∧ d=1 ∧ e=0 := by omega
/-- Transfer from a globally cleared sum to the six local masks.
Here U is the 3-coprime factor in L/(60h), and R is the
remaining contribution after removing six highest-layer sites. -/
theorem triadic_six_transfer (a b c d e f U R L : ℕ)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f=1)
    (hU : Nat.Coprime 9 U) (hR : 9 ∣ R) (hL : 9 ∣ L)
    (hs : U*(60*a+30*b+20*c+15*d+12*e+10*f)+R=L) :
    c=1 ∧
    ((a=1 ∧ b=0 ∧ d=0 ∧ e=0) ∨
     (a=0 ∧ b=0 ∧ d=1 ∧ e=0) ∨
     (a=1 ∧ b=1 ∧ d=1 ∧ e=0) ∨
     (a=0 ∧ b=1 ∧ d=0 ∧ e=1) ∨
     (a=1 ∧ b=0 ∧ d=1 ∧ e=1)) := by
  have ht : 9 ∣ U*(60*a+30*b+20*c+15*d+12*e+10*f)+R := by rw [hs]; exact hL
  have huv := (Nat.dvd_add_iff_left hR).mpr ht
  have hm := Nat.mod_eq_zero_of_dvd (hU.dvd_of_dvd_mul_left huv)
  exact triadic_six_mask a b c d e f ha hb hc hd he hf hm

/-- The relation remains valid for all a>2h: first two carriers
absent, leaving only 3h,4h,6h selected among the six sites. -/
theorem triadic_six_transfer_forced (a b c d e f U R L : ℕ)
    (ha : a=0) (hb : b=0) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f=1)
    (hU : Nat.Coprime 9 U) (hR : 9 ∣ R) (hL : 9 ∣ L)
    (hs : U*(60*a+30*b+20*c+15*d+12*e+10*f)+R=L) :
    c=1 ∧ d=1 ∧ e=0 := by
  have hh := triadic_six_transfer a b c d e f U R L (by omega) (by omega) hc hd he hf hU hR hL hs
  omega
/-- Exact clearing coefficient for each of the six carrier sites.
This arithmetic is independent of the triadic scale h. -/
theorem six_carrier_weight (h U c : ℕ) (hh : 0<h) (hc : 1≤c ∧ c≤6) :
    (60*h*U)/(c*h) = U*(60/c) := by
  have hd : c∣60 := by obtain ⟨h1,h2⟩ := hc; interval_cases c <;> decide
  have hcp : 0<c := by omega
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos hcp hh)
  have hmul := Nat.div_mul_cancel hd
  calc
    60*h*U = ((60/c)*c)*h*U := by rw [hmul]
    _ = U*(60/c)*(c*h) := by ring
#print axioms six_carrier_weight
#print axioms triadic_six_transfer_forced
#print axioms triadic_six_transfer
#print axioms triadic_carry_contact_excluded
#print axioms triadic_carry_witnesses
#print axioms triadic_six_mask
#print axioms triadic_six_forced
end Erdos287
