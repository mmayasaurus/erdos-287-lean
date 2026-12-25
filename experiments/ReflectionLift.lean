module
public import ReflectionObstruction
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic
@[expose] public section
namespace Erdos287

/-- Two asymmetric contributions must satisfy the exact
multiplicative inverse relation after the paired weights cancel. -/
theorem reflection_two_residue (P L d e R : ℕ)
    (hd : d∣L) (he : e∣L) (hc : P.Coprime L)
    (hr : P∣R) (hs : L/d+L/e+R=L) :
    d*e ≡ d+e [MOD P] := by
  have hmul := congrArg (fun z : ℕ=>d*e*z) hs
  simp only [Nat.mul_add] at hmul
  have h1 : d*e*(L/d)=e*L := by
    calc _=e*(L/d*d) := by ring
         _=_ := by rw [Nat.div_mul_cancel hd]
  have h2 : d*e*(L/e)=d*L := by
    calc _=d*(L/e*e) := by ring
         _=_ := by rw [Nat.div_mul_cancel he]
  rw [h1,h2] at hmul
  have hR : d*e*R ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hr _)
  have h : (d+e)*L ≡ d*e*L [MOD P] := by
    have h' := (Nat.ModEq.refl (e*L+d*L)).add hR
    rw [hmul,Nat.add_zero,←Nat.add_mul,Nat.add_comm e d] at h'
    exact h'.symm
  exact (Nat.ModEq.cancel_right_of_coprime hc h).symm

theorem reflection_two_shift (P L d e R : ℕ)
    (hd : d∣L) (he : e∣L) (hc : P.Coprime L)
    (hr : P∣R) (hs : L/d+L/e+R=L)
    (hd0 : 0<d) (he0 : 0<e) :
    (d-1)*(e-1) ≡ 1 [MOD P] := by
  have h := reflection_two_residue P L d e R hd he hc hr hs
  have h' : (d-1)*(e-1)+(d+e) = d*e+1 := by
    calc
      _ = (d-1)*(e-1)+(d-1+1+(e-1+1)) := by congr 1; omega
      _ = (d-1+1)*(e-1+1)+1 := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤d),Nat.sub_add_cancel (by omega : 1≤e)]
  have hh : (d-1)*(e-1)+(d+e) ≡ (1+(d+e)) [MOD P] := by
    rw [h']
    simpa [Nat.add_comm] using h.add (Nat.ModEq.refl 1)
  exact Nat.ModEq.add_right_cancel' (d+e) hh

/-- One reflected pair yields a nonzero next valuation digit if
the modulus is prime, the reflection sum has exactly one factor,
and the clearing denominator is coprime to the prime. -/
theorem reflection_single_lift_nonzero (p L d e T : ℕ)
    (_hp : p.Prime) (hc : p.Coprime L)
    (hT : d+e=T) (ht : ¬p^2∣T)
    (hd : d∣L) (he : e∣L) :
    ¬p^2∣L/d+L/e := by
  intro h
  have hm : (d*e)*(L/d+L/e)=T*L := by
    rw [Nat.mul_add]
    calc
      d*e*(L/d)+d*e*(L/e) = e*(L/d*d)+d*(L/e*e) := by ring
      _ = T*L := by rw [Nat.div_mul_cancel hd,Nat.div_mul_cancel he,←Nat.add_mul,Nat.add_comm e d,hT]
  have hdiv : p^2∣T*L := hm ▸ dvd_mul_of_dvd_right h _
  exact ht ((hc.pow_left 2).dvd_of_dvd_mul_right hdiv)

/-- Regression: two-site asymmetry can pass the reflected residue
and the gap condition, so the two-site test alone is insufficient. -/
def reflectFixture17 : List ℕ := [5,6,7,8,10,12]
theorem reflection_fixture17 :
    reflectFixture17.Pairwise (·<·) ∧
    (∀ i : Fin 5,reflectFixture17[i.val+1]!≤reflectFixture17[i.val]!+2) ∧
    (6-1)*(8-1) ≡ 1 [MOD 17] := by decide +kernel

#print axioms reflection_two_residue
#print axioms reflection_two_shift
#print axioms reflection_single_lift_nonzero
#print axioms reflection_fixture17
end Erdos287

namespace Erdos287
/-- A two-pair second-layer test expressed with cleared local
weights. If T has exactly one p factor, the pair products must
sum to zero modulo p when their combined numerator loses p². -/
theorem two_reflected_pairs_lift (p T L a b c d : ℕ)
    (hp : p.Prime) (hcop : p.Coprime L)
    (ha : a+b=T) (hc : c+d=T)
    (hP : p∣T) (hnP : ¬p^2∣T)
    (haL : a∣L) (hbL : b∣L) (hcL : c∣L) (hdL : d∣L)
    (hzero : p^2∣L/a+L/b+(L/c+L/d)) :
    p∣a*b+c*d := by
  have h1 : (a*b)*(L/a+L/b)=T*L := by
    rw [Nat.mul_add]
    calc
      _ = b*(L/a*a)+a*(L/b*b) := by ring
      _ = _ := by rw [Nat.div_mul_cancel haL,Nat.div_mul_cancel hbL,←Nat.add_mul,Nat.add_comm b a,ha]
  have h2 : (c*d)*(L/c+L/d)=T*L := by
    rw [Nat.mul_add]
    calc
      _ = d*(L/c*c)+c*(L/d*d) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hcL,Nat.div_mul_cancel hdL,←Nat.add_mul,Nat.add_comm d c,hc]
  have hmul : (a*b*(c*d))*(L/a+L/b+(L/c+L/d))=T*L*(a*b+c*d) := by
    calc
      _ = c*d*((a*b)*(L/a+L/b))+a*b*((c*d)*(L/c+L/d)) := by ring
      _ = _ := by rw [h1,h2];ring
  have hz : p^2∣T*L*(a*b+c*d) := hmul ▸ dvd_mul_of_dvd_right hzero _
  obtain ⟨t,ht⟩ := hP
  rw [ht,pow_two] at hz hnP
  have hdiv : p∣t*L*(a*b+c*d) := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    convert hz using 1; ring
  have htc : ¬p∣t := by
    intro h
    exact hnP (Nat.mul_dvd_mul_left p h)
  have hc' : ¬p∣L := hp.coprime_iff_not_dvd.mp hcop
  rcases hp.dvd_mul.mp hdiv with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact False.elim (htc h)
    · exact False.elim (hc' h)
  · exact h

/-- With b≡−a and d≡−c, the second-layer condition becomes
a²+c² ≡ 0 modulo p. -/
theorem two_reflected_square_condition (p T L a b c d : ℕ)
    (hp : p.Prime) (hcop : p.Coprime L)
    (ha : a+b=T) (hc : c+d=T)
    (hP : p∣T) (hnP : ¬p^2∣T)
    (haL : a∣L) (hbL : b∣L) (hcL : c∣L) (hdL : d∣L)
    (hzero : p^2∣L/a+L/b+(L/c+L/d)) :
    p∣a^2+c^2 := by
  have h := two_reflected_pairs_lift p T L a b c d hp hcop ha hc hP hnP haL hbL hcL hdL hzero
  have he : a^2+c^2+(a*b+c*d)=T*(a+c) := by
    calc
      _ = a*(a+b)+c*(c+d) := by ring
      _ = _ := by rw [ha,hc];ring
  apply (Nat.dvd_add_iff_left h).mpr
  rw [he]
  exact dvd_mul_of_dvd_left hP _
#print axioms two_reflected_pairs_lift
#print axioms two_reflected_square_condition
end Erdos287

namespace Erdos287
/-- At primes 3 mod 4, two symmetric reflected pairs cannot
cancel to the second p-adic layer under the stated hypotheses. -/
theorem two_reflected_lift_impossible (p T L a b c d : ℕ)
    (hp : p.Prime) (hp4 : p%4=3) (hcop : p.Coprime L)
    (ha : a+b=T) (hc : c+d=T)
    (hP : p∣T) (hnP : ¬p^2∣T)
    (haL : a∣L) (hbL : b∣L) (hcL : c∣L) (hdL : d∣L) :
    ¬p^2∣L/a+L/b+(L/c+L/d) := by
  intro hzero
  have h := two_reflected_square_condition p T L a b c d hp hcop ha hc hP hnP haL hbL hcL hdL hzero
  let : Fact p.Prime := ⟨hp⟩
  have hmod : ((a:ZMod p)^2+(c:ZMod p)^2)=0 := by
    have hz : (((a^2+c^2:ℕ):ZMod p))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    exact hz
  have ha0 : (a:ZMod p)≠0 := by
    intro hz
    have hdv : p∣a := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact (hp.coprime_iff_not_dvd.mp hcop) (dvd_trans hdv haL)
  have heq : (a:ZMod p)^2=-(c:ZMod p)^2 := eq_neg_of_add_eq_zero_left hmod
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq ha0 heq) hp4
#print axioms two_reflected_lift_impossible
end Erdos287
