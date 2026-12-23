module
public import Std
@[expose] public section
namespace Erdos287
/-- Base-B encoding of a list of nonnegative coefficients. -/
def packDigits (B : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x+B*packDigits B xs
/-- Exact digit recovery provided each coefficient is smaller than base. -/
theorem packedList_digit (B : Nat) (hB : 0<B) (xs : List Nat)
    (h : ∀ x∈xs,x<B) (i : Nat) :
    (packDigits B xs / B^i)%B = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [packDigits]
  | cons x xs ih =>
    have hx : x<B := h x (by simp)
    have ht : ∀ y∈xs,y<B := fun y hy=>h y (by simp [hy])
    cases i with
    | zero =>
      simp [packDigits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ i =>
      have hd : (x+B*packDigits B xs)/B = packDigits B xs := by
        rw [Nat.add_comm,Nat.mul_add_div hB,Nat.div_eq_of_lt hx,Nat.add_zero]
      rw [Nat.pow_succ,Nat.mul_comm (B^i) B,←Nat.div_div_eq_div_mul]
      simp only [packDigits, hd, List.getElem?_cons_succ]
      exact ih ht i
#print axioms packedList_digit
end Erdos287

namespace Erdos287
/-- A pointwise sum encodes as ordinary integer addition regardless
of base. Digit recovery imposes the separate no-carry condition. -/
def addDigits : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::addDigits xs ys
theorem pack_addDigits (B : Nat) (xs ys : List Nat) :
    packDigits B (addDigits xs ys)=packDigits B xs+packDigits B ys := by
  induction xs generalizing ys with
  | nil => simp [addDigits,packDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addDigits, packDigits]
    | cons y ys =>
      simp only [addDigits,packDigits,ih,Nat.mul_add]
      omega
#print axioms pack_addDigits
end Erdos287

namespace Erdos287
theorem pack_append (B : Nat) (xs ys : List Nat) :
    packDigits B (xs++ys)=packDigits B xs+B^xs.length*packDigits B ys := by
  induction xs with
  | nil => simp [packDigits]
  | cons x xs ih =>
    simp only [List.cons_append,packDigits,List.length_cons,ih,Nat.mul_add,Nat.pow_succ]
    rw [Nat.mul_comm (B^xs.length) B, Nat.mul_assoc]
    omega
theorem pack_bound (B : Nat) (hB : 0<B) (xs : List Nat)
    (h : ∀ x∈xs,x<B) : packDigits B xs<B^xs.length := by
  induction xs with
  | nil => simp [packDigits]
  | cons x xs ih =>
    have hx : x<B := h x (by simp)
    have ht : ∀ y∈xs,y<B := fun y hy=>h y (by simp [hy])
    have hp := ih ht
    have hb := Nat.mul_le_mul_left B (show packDigits B xs+1≤B^xs.length by omega)
    rw [Nat.mul_add,Nat.mul_one] at hb
    simp only [packDigits,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (B^xs.length) B]
    omega
/-- Rotate a packed list by moving its high block to the bottom. -/
theorem pack_rotate_blocks (B : Nat) (hB : 0<B) (xs ys : List Nat)
    (hx : ∀ x∈xs,x<B) :
    packDigits B (ys++xs) =
    (packDigits B (xs++ys) % B^xs.length)*B^ys.length +
    packDigits B (xs++ys) / B^xs.length := by
  have h := pack_bound B hB xs hx
  have hp : 0<B^xs.length := Nat.pow_pos hB
  rw [pack_append,pack_append, Nat.add_comm (packDigits B xs),
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h, Nat.mul_add_div hp,
    Nat.div_eq_of_lt h, Nat.add_zero]
  rw [Nat.mul_comm (packDigits B xs),Nat.add_comm]
#print axioms pack_bound
#print axioms pack_rotate_blocks
end Erdos287

namespace Erdos287
/-- The actual shift-mask-OR rotation in the fast counter is exact for
a packed vector split into two blocks. -/
theorem pack_rotate_bitwise (bits : Nat) (xs ys : List Nat)
    (hx : ∀ x∈xs,x<2^bits) (hy : ∀ y∈ys,y<2^bits) :
    let a := packDigits (2^bits) (xs++ys)
    (((a <<< (bits*ys.length)) &&& (2^(bits*(xs.length+ys.length))-1))
      ||| (a >>> (bits*xs.length))) = packDigits (2^bits) (ys++xs) := by
  dsimp
  have hB : 0<2^bits := Nat.two_pow_pos _
  have hX := pack_bound _ hB xs hx
  have hY := pack_bound _ hB ys hy
  have he : 2^(bits*xs.length) = (2^bits)^xs.length := by rw [Nat.pow_mul]
  have hf : 2^(bits*ys.length) = (2^bits)^ys.length := by rw [Nat.pow_mul]
  have hg : 2^(bits*(xs.length+ys.length))=(2^bits)^xs.length*(2^bits)^ys.length := by
    rw [Nat.mul_add,Nat.pow_add,he,hf]
  rw [Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,he,hf,hg,pack_append]
  have hmod : ((packDigits (2^bits) xs+(2^bits)^xs.length*packDigits (2^bits) ys)*(2^bits)^ys.length) %
      ((2^bits)^xs.length*(2^bits)^ys.length) = packDigits (2^bits) xs*(2^bits)^ys.length := by
    rw [Nat.mul_comm (packDigits (2^bits) xs+(2^bits)^xs.length*packDigits (2^bits) ys) ((2^bits)^ys.length),
        Nat.mul_comm ((2^bits)^xs.length) ((2^bits)^ys.length), Nat.mul_mod_mul_left,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hX,Nat.mul_comm]
  rw [hmod, Nat.add_comm (packDigits (2^bits) xs),Nat.mul_add_div (Nat.pow_pos hB),
    Nat.div_eq_of_lt hX,Nat.add_zero]
  rw [←hf, Nat.mul_comm (packDigits (2^bits) xs), ←Nat.two_pow_add_eq_or_of_lt (hf.symm ▸ hY),
    hf, pack_append, Nat.add_comm]
end Erdos287
#print axioms Erdos287.pack_rotate_bitwise

namespace Erdos287
/-- One step of the exact bit-packed algorithm is ordinary coefficient
addition with the cyclically rotated coefficients. No digit carry is
needed in this identity; a separate coefficient bound guarantees recovery. -/
theorem packed_count_step (bits : Nat) (xs ys : List Nat)
    (hx : ∀ x∈xs,x<2^bits) (hy : ∀ y∈ys,y<2^bits) :
    let a := packDigits (2^bits) (xs++ys)
    a+(((a<<<(bits*ys.length)) &&& (2^(bits*(xs.length+ys.length))-1))
      ||| (a >>> (bits*xs.length))) =
      packDigits (2^bits) (addDigits (xs++ys) (ys++xs)) := by
  dsimp
  rw [pack_rotate_bitwise bits xs ys hx hy,pack_addDigits]
#print axioms packed_count_step
end Erdos287
