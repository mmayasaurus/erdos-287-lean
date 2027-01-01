import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cross37A : Finset ℕ := {148,370}
def cross37B : Finset ℕ := {222,370,444}
def cross53A : Finset ℕ := {106,212,424,530}
def cross53B : Finset ℕ := {106,318,424,530,636}
def crossFourD (b c d:Bool):Finset ℕ :=
  (if b then crossRowA else crossRowB)∪(if c then cross37A else cross37B)∪(if d then cross53A else cross53B)
def crossFourS (b c d:Bool):Finset ℕ := mrA\crossFourD b c d

theorem cross_four_mass : ∀ b c d:Bool,crootMass (crossFourD b c d)=
    997/52080+7/740+39/2120:=by decide +kernel
theorem cross_four_guard : ∀ b c d:Bool,∀ n∈crossFourD b c d,
    100<n∧n<730∧n-1∈crossFourS b c d∧n+1∈crossFourS b c d:=by decide +kernel
theorem cross_four_geometry (b c d:Bool):
    gapSafe (crossFourS b c d) 100 730:=by
  apply croot_protected_union_deletion mrA (crossFourD b c d) 100 730 mr_geometry
  · have h:∀ b c d:Bool,crossFourD b c d⊆mrA:=by decide +kernel
    exact h b c d
  · exact fun h=>lt_irrefl _ (cross_four_guard b c d 100 h).1
  · exact fun h=>lt_irrefl _ (cross_four_guard b c d 730 h).2.1
  · exact cross_four_guard b c d
theorem cross_four_digits : ∀ b c d:Bool,
    (29∣∑ n∈crossFourS b c d,Nat.lcmUpto 730/n)∧
    (31∣∑ n∈crossFourS b c d,Nat.lcmUpto 730/n)∧
    (37∣∑ n∈crossFourS b c d,Nat.lcmUpto 730/n)∧
    (53∣∑ n∈crossFourS b c d,Nat.lcmUpto 730/n)∧
    (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈crossFourS b c d,Nat.lcmUpto 730/n):=by decide +kernel
theorem cross_four_distinct : ∀ b c d b' c' d':Bool,
    crossFourD b c d=crossFourD b' c' d'→ b=b'∧c=c'∧d=d':=by decide +kernel
theorem cross_four_reserve : ∀ b c d:Bool,Disjoint (crossFourD b c d) ppP:=by decide +kernel
theorem cross_four_card : ∀ b c d:Bool,
    (crossFourD b c d).card=6+(if c then 2 else 3)+(if d then 4 else 5):=by decide +kernel
#print axioms cross_four_mass
#print axioms cross_four_geometry
#print axioms cross_four_digits
#print axioms cross_four_distinct
#print axioms cross_four_reserve
#print axioms cross_four_card
end
end Erdos287
