module
public import TemplateBatchSound
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287

/-- If two edge differences are both divisible by p, their
linear forms necessarily have zero slope determinant modulo p.
The two endpoints may coincide in residue, in which case
the collision is not necessarily incompatible. -/
theorem template_collision_determinant (p T l v m w : Nat)
    (ha : p∣T*l+v) (hb : p∣T*m+w) :
    l*w≡m*v [MOD p] := by
  have h1 : p∣m*(T*l+v) := dvd_mul_of_dvd_right ha _
  have h2 : p∣l*(T*m+w) := dvd_mul_of_dvd_right hb _
  have he : m*(T*l+v) ≡ l*(T*m+w) [MOD p] :=
    (Nat.mod_eq_zero_of_dvd h1).trans (Nat.mod_eq_zero_of_dvd h2).symm
  have he' : T*l*m+m*v ≡ T*l*m+l*w [MOD p] := by
    simpa [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using he
  exact (Nat.ModEq.add_left_cancel' _ he').symm

/-- The generalized CRT imposes exactly one common-gcd check
on any pair of constraints, a necessary condition that does
not require the edge differences to be coprime. -/
theorem template_common_gcd_necessary (a b m n t : Nat)
    (ha : m∣t+a) (hb : n∣t+b) :
    a≡b [MOD Nat.gcd m n] := by
  have h1 := (Nat.gcd_dvd_left m n).trans ha
  have h2 := (Nat.gcd_dvd_right m n).trans hb
  have he : t+a≡t+b [MOD Nat.gcd m n] :=
    (Nat.mod_eq_zero_of_dvd h1).trans (Nat.mod_eq_zero_of_dvd h2).symm
  exact Nat.ModEq.add_left_cancel' _ he

/-- If the same t is chosen from two residue classes mod m and n,
their common-gcd residues agree. This is independent of the
size of the shifted labels. -/
theorem template_compatible_shift (a b m n t : Nat)
    (ha : t≡a [MOD m]) (hb : t≡b [MOD n]) :
    a≡b [MOD Nat.gcd m n] :=
  (Nat.ModEq.of_dvd (Nat.gcd_dvd_left m n) ha).symm.trans
    (Nat.ModEq.of_dvd (Nat.gcd_dvd_right m n) hb)

/-- Common endpoint collisions are automatically compatible:
if d,e divide different distances from the same point, any
shift making that point divisible by both meets their common
gcd constraint. -/
theorem template_shared_endpoint_compatible (a b c : Nat)
    (hab : a<b) (hac : a<c) :
    b≡c [MOD Nat.gcd (b-a) (c-a)] := by
  have hx : Nat.gcd (b-a) (c-a)∣ b-a := Nat.gcd_dvd_left _ _
  have hy : Nat.gcd (b-a) (c-a)∣ c-a := Nat.gcd_dvd_right _ _
  have h1 : a≡b [MOD Nat.gcd (b-a) (c-a)] :=
    (Nat.modEq_iff_dvd' (Nat.le_of_lt hab)).mpr hx
  have h2 : a≡c [MOD Nat.gcd (b-a) (c-a)] :=
    (Nat.modEq_iff_dvd' (Nat.le_of_lt hac)).mpr hy
  exact h1.symm.trans h2

#print axioms template_collision_determinant
#print axioms template_common_gcd_necessary
#print axioms template_compatible_shift
#print axioms template_shared_endpoint_compatible
end Erdos287

namespace Erdos287
/-- Mathlib's generalized CRT shows that the compatibility
condition is also sufficient for two residues. The new shift
can always be chosen below the lcm of the moduli. -/
theorem template_compatible_shift_exists (a b m n : Nat)
    (hm : 0<m) (hn : 0<n) (h : a≡b [MOD Nat.gcd m n]) :
    ∃ t : Nat, t<Nat.lcm m n ∧ t≡a [MOD m] ∧ t≡b [MOD n] := by
  let t := Nat.chineseRemainder' h
  exact ⟨t,Nat.chineseRemainder'_lt_lcm h hm.ne' hn.ne',t.prop⟩
#print axioms template_compatible_shift_exists
end Erdos287

namespace Erdos287
/-- When two moduli share a common prime but all congruences
are compatible, replacing them by a single lcm is exact. -/
theorem template_lcm_modEq (x y m n : Nat) :
    (x≡y [MOD m] ∧ x≡y [MOD n]) ↔ x≡y [MOD Nat.lcm m n] :=
  Nat.modEq_and_modEq_iff_modEq_lcm
#print axioms template_lcm_modEq
end Erdos287
namespace Erdos287
/-- A collision with different basepoint residues is a genuine
obstruction, independent of our chosen CRT algorithm. -/
theorem template_incompatible_edges (a b d e p : Nat)
    (hd : p∣d) (he : p∣e) (hne : ¬a≡b [MOD p]) :
    ¬∃ t : Nat,d∣t+a ∧ e∣t+b := by
  rintro ⟨t,ha,hb⟩
  have h1 : p∣t+a := hd.trans ha
  have h2 : p∣t+b := he.trans hb
  have h : t+a≡t+b [MOD p] :=
    (Nat.mod_eq_zero_of_dvd h1).trans (Nat.mod_eq_zero_of_dvd h2).symm
  exact hne (Nat.ModEq.add_left_cancel' _ h)
#print axioms template_incompatible_edges

/-- A single compatible shared-endpoint collision is illustrated
by the offsets 10, 16, 22: differences 6,12,6 share p=3, but shift
2 satisfies all congruences. -/
theorem template_collision_fixture :
    ([10,16,22]:List Nat).Pairwise (fun a b => a<b ∧ b-a∣2+a) := by decide +kernel
#print axioms template_collision_fixture
end Erdos287

namespace Erdos287
/-- A template is unchanged by multiplying all labels by the
same positive factor; the adjacent multiples cofactors are
unchanged, so merely rescaling is no genuine compression. -/
theorem template_scale_pair (a b k : Nat)
    (hk : 0<k) (hab : a<b) (hd : b-a∣a) :
    k*a<k*b ∧ k*b-k*a∣k*a ∧ (k*a)/(k*b-k*a)=a/(b-a) := by
  have hsub : k*b-k*a=k*(b-a) := (Nat.mul_sub_left_distrib k b a).symm
  refine ⟨Nat.mul_lt_mul_of_pos_left hab hk,?_,?_⟩
  · rw [hsub]
    exact Nat.mul_dvd_mul_left k hd
  · rw [hsub,Nat.mul_div_mul_left _ _ hk]
#print axioms template_scale_pair
end Erdos287
namespace Erdos287
/-- A concrete pair of edge differences can collide while
remaining compatible. All three triangle edges share the
same prime residue and may be kept. -/
theorem template_triangle_collision :
    (3∣16-10) ∧ (3∣22-10) ∧ (3∣22-16) ∧
       (10≡16 [MOD 3]) ∧ (16≡22 [MOD 3]) := by decide +kernel
#print axioms template_triangle_collision
end Erdos287
