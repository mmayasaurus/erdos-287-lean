import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
/-! Two distinct positive cofactors with sum below the modulus give
four distinct signed inverse sums.  The sign is immaterial: complement
the corresponding bit to translate the residue menu. -/
theorem inverse_pair_injective (p a b : ℕ) [Fact p.Prime]
    (ha : 0<a) (hb : 0<b) (hab : a≠b) (h : a+b<p) :
    Function.Injective (fun xy : Bool×Bool =>
      (if xy.1 then (a:ZMod p)⁻¹ else 0) + (if xy.2 then (b:ZMod p)⁻¹ else 0)) := by
  have ha0 : (a:ZMod p)≠0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff a p).mp h0
    have := Nat.le_of_dvd ha hd
    omega
  have hb0 : (b:ZMod p)≠0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff b p).mp h0
    have := Nat.le_of_dvd hb hd
    omega
  have hab' : (a:ZMod p)≠(b:ZMod p) := by
    intro h0
    have h' := congrArg ZMod.val h0
    apply hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show a<p by omega),
      Nat.mod_eq_of_lt (show b<p by omega)] using h'
  have hsum : (a:ZMod p)+(b:ZMod p)≠0 := by
    rw [←Nat.cast_add]
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff (a+b) p).mp h0
    have := Nat.le_of_dvd (by omega : 0<a+b) hd
    omega
  have hdiff : (a:ZMod p)⁻¹ ≠ (b:ZMod p)⁻¹ := by
    intro he
    exact hab' (inv_injective he)
  have hsumInv : (a:ZMod p)⁻¹+(b:ZMod p)⁻¹≠0 := by
    intro he
    apply hsum
    field_simp [ha0,hb0] at he
    simpa [add_comm] using he
  have hiA : (a:ZMod p)⁻¹≠0 := inv_ne_zero ha0
  have hiB : (b:ZMod p)⁻¹≠0 := inv_ne_zero hb0
  rintro ⟨x,y⟩ ⟨z,w⟩ he
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp_all
#print axioms inverse_pair_injective
/-- Allow independent signs by replacing the bit at each negative
coefficient with its complement, resulting in a common translation. -/
theorem signed_inverse_pair_injective (p a b : ℕ) [Fact p.Prime]
    (ha : 0<a) (hb : 0<b) (hab : a≠b) (h : a+b<p)
    (sa sb : Bool) :
    Function.Injective (fun xy : Bool×Bool =>
      (if xy.1 then (if sa then -(a:ZMod p)⁻¹ else (a:ZMod p)⁻¹) else 0) +
      (if xy.2 then (if sb then -(b:ZMod p)⁻¹ else (b:ZMod p)⁻¹) else 0)) := by
  let f : Bool×Bool → ZMod p := fun xy =>
    (if xy.1 then (a:ZMod p)⁻¹ else 0)+(if xy.2 then (b:ZMod p)⁻¹ else 0)
  let g : Bool×Bool → Bool×Bool := fun xy => (Bool.xor xy.1 sa,Bool.xor xy.2 sb)
  let C : ZMod p := (if sa then (a:ZMod p)⁻¹ else 0)+(if sb then (b:ZMod p)⁻¹ else 0)
  have hf : Function.Injective f := inverse_pair_injective p a b ha hb hab h
  have hg : Function.Injective g := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    cases sa <;> cases sb <;> cases x <;> cases y <;> cases z <;> cases w <;> simp_all [g]
  have htranslate (xy : Bool×Bool) :
      f (g xy)-C =
        (if xy.1 then (if sa then -(a:ZMod p)⁻¹ else (a:ZMod p)⁻¹) else 0) +
        (if xy.2 then (if sb then -(b:ZMod p)⁻¹ else (b:ZMod p)⁻¹) else 0) := by
    rcases xy with ⟨x,y⟩
    cases sa <;> cases sb <;> cases x <;> cases y <;> simp [f,g,C] <;> ring
  intro x y he
  dsimp only at he
  rw [←htranslate x,←htranslate y] at he
  apply hg
  apply hf
  linear_combination he
#print axioms signed_inverse_pair_injective
