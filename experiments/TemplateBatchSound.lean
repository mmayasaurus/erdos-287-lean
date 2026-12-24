module
public import TemplatePrimePacking
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287

/-- A compatibility check for one new shift merges the old
and new systems without checking the labels individually. -/
theorem shift_crt_merge_sound (r m s n x : Nat)
    (hxm : x≡r [MOD m]) (_hxn : x≡s [MOD n])
    (u d : Nat) (hd : d∣m) (hu : d∣r+u) :
    d∣x+u := by
  have h := (Nat.ModEq.of_dvd hd hxm).add_right u
  change (x+u)%d=(r+u)%d at h
  exact Nat.dvd_of_mod_eq_zero (h.trans (Nat.mod_eq_zero_of_dvd hu))

/-- A shift satisfying the edge congruences yields the full
difference-divisibility property. The verifier need only check
the compact offsets and one common shift. -/
theorem shift_template_pairwise (Z : List Nat) (t : Nat)
    (hpos : 0<t)
    (hpair : Z.Pairwise (fun a b => a<b ∧ b-a∣t+a)) :
    (Z.map (fun a=>t+a)).Pairwise
      (fun a b=>0<a ∧ a<b ∧ b-a∣a) := by
  rw [List.pairwise_map]
  apply hpair.imp
  intro a b h
  have hdiff : t+b-(t+a)=b-a := by omega
  exact ⟨by omega,by omega,by rw [hdiff];exact h.2⟩

/-- Any CRT solution is stable under an extra multiple of a
common modulus. Thus taking a positive shift does not require
re-solving the edge system. -/
theorem shift_template_stable (Z : List Nat) (t M k : Nat)
    (hS : Z.Pairwise (fun a b=>a<b ∧ b-a∣t+a))
    (hM : Z.Pairwise (fun a b=>b-a∣M)) :
    Z.Pairwise (fun a b=>a<b ∧ b-a∣t+M*k+a) := by
  induction Z with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨h1,h2⟩:=List.pairwise_cons.mp hS
    obtain ⟨h3,h4⟩:=List.pairwise_cons.mp hM
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih h2 h4⟩
    intro b hb
    refine ⟨(h1 b hb).1,?_⟩
    have hh := Nat.dvd_add (h1 b hb).2 (dvd_mul_of_dvd_left (h3 b hb) k)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- Batch gcd detection: one remainder of the product modulo
d² is enough to test whether the remaining factors share any
prime with d. This identity underlies the product-tree scan. -/
theorem batch_gcd_remainder (d P : Nat) (hd : 0<d) :
    ((d*P)%(d*d))/d=P%d := by
  rw [Nat.mul_mod_mul_left]
  exact Nat.mul_div_cancel_left _ hd

theorem batch_gcd_detection (d P : Nat) (hd : 0<d) :
    Nat.gcd d (((d*P)%(d*d))/d)=Nat.gcd d P := by
  rw [batch_gcd_remainder d P hd]
  exact (Nat.gcd_comm d (P%d)).trans (Nat.gcd_rec d P).symm

#print axioms shift_crt_merge_sound
#print axioms shift_template_pairwise
#print axioms shift_template_stable
#print axioms batch_gcd_remainder
#print axioms batch_gcd_detection
end Erdos287

namespace Erdos287
/-- Efficient modular check for a shift represented in base B.
Each intermediate accumulator is reduced modulo the edge
difference, so no large division of a full shift is required. -/
def shiftWordValue (B : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a b=>a*B+b) 0

def shiftWordResidue (B d : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a b=>(a*B+b)%d) 0

theorem shift_word_fold_mod (B d : Nat) (xs : List Nat) (a : Nat) :
    xs.foldl (fun a b=>(a*B+b)%d) (a%d) =
      (xs.foldl (fun a b=>a*B+b) a)%d := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h : (a%d*B+x)%d=(a*B+x)%d := by
      rw [Nat.add_mod (a%d*B) x, Nat.mul_mod, Nat.mod_mod,
          ←Nat.mul_mod, ←Nat.add_mod]
    rw [h,ih]

theorem shift_word_residue_sound (B d : Nat) (xs : List Nat) :
    shiftWordResidue B d xs=shiftWordValue B xs%d := by
  simpa [shiftWordValue,shiftWordResidue] using shift_word_fold_mod B d xs 0

theorem shift_word_edge_sound (B a b : Nat) (xs : List Nat)
    (h : (shiftWordResidue B (b-a) xs+a)%(b-a)=0) :
    b-a∣shiftWordValue B xs+a := by
  apply Nat.dvd_of_mod_eq_zero
  rw [shift_word_residue_sound] at h
  simpa [Nat.add_mod] using h

theorem shift_word_template_sound (B : Nat) (xs Z : List Nat)
    (hpos : 0<shiftWordValue B xs)
    (h : Z.Pairwise (fun a b=>a<b ∧
      (shiftWordResidue B (b-a) xs+a)%(b-a)=0)) :
    (Z.map (fun a=>shiftWordValue B xs+a)).Pairwise (fun a b=>0<a ∧ a<b ∧ b-a∣a) := by
  apply shift_template_pairwise Z _ hpos
  exact h.imp (fun h=>⟨h.1,shift_word_edge_sound B _ _ xs h.2⟩)

#print axioms shift_word_fold_mod
#print axioms shift_word_residue_sound
#print axioms shift_word_edge_sound
#print axioms shift_word_template_sound
end Erdos287
