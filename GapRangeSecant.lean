module

public import Window
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos287

theorem rat_weighted_domination (w : Nat → ℚ) (xs ys : List Nat) (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) (hw : ∀ x, 0 ≤ w x) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    clear hs hn
    induction ys with
    | nil => simp
    | cons y ys ih => simpa only [List.map_cons,List.sum_cons] using add_nonneg (hw y) ih
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    obtain ⟨pre, post, _, hy, herase⟩ := List.exists_erase_eq (hs a (by simp))
    have ht := ih (ys.erase a) hxs (fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun e => ha (e ▸ hx))).2 (hs x (by simp [hx])))
    rw [herase] at ht
    rw [hy]
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append] at *
    linarith

theorem range_sum_twice (a k : Nat) :
    2*(List.range' a k).sum = k*(2*a+k-1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.sum_cons, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ k =>
      have e : 2*(a+1)+(k+1)-1 = 2*a+k+2 := by omega
      have f : 2*a+(k+1+1)-1 = 2*a+k+1 := by omega
      change 2*a + (k+1)*(2*(a+1)+(k+1)-1) = (k+1+1)*(2*a+(k+1+1)-1)
      rw [e,f]
      ring

theorem reciprocal_secant (a b x : ℚ) (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    1/x ≤ (a+b-x)/(a*b) := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hb : 0 < b := lt_of_lt_of_le hx hxb
  apply (div_le_div_iff₀ hx (mul_pos ha hb)).2
  have h := mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)
  nlinarith only [h]

theorem reciprocal_block_secant (a b : ℚ) (xs : List ℚ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    (xs.map (fun x => 1/x)).sum ≤ ((xs.length:ℚ)*(a+b)-xs.sum)/(a*b) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,r⟩ := h x (by simp)
    have hs := reciprocal_secant a b x ha l r
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have e : ((xs.length:ℚ)+1)*(a+b)-(x+xs.sum) =
        (a+b-x)+((xs.length:ℚ)*(a+b)-xs.sum) := by ring
    rw [e,add_div]
    exact add_le_add hs ht

theorem range_secant (a k : Nat) (ha : 0 < a) (hk : 0 < k) :
    unitSum (List.range' a k) ≤
      (k:ℚ) * ((a:ℚ) + (a+k-1:Nat)) / (2 * (a:ℚ) * (a+k-1:Nat)) := by
  let b : Nat := a+k-1
  let R := (List.range' a k).map (fun n : Nat => (n:ℚ))
  have hR : ∀ x ∈ R, (a:ℚ) ≤ x ∧ x ≤ (b:ℚ) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,hn⟩ := List.mem_range'.mp hn
    have e : a ≤ n ∧ n ≤ b := by dsimp [b]; omega
    exact ⟨by exact_mod_cast e.1, by exact_mod_cast e.2⟩
  have hab : a ≤ b := by dsimp [b]; omega
  have h := reciprocal_block_secant (a:ℚ) (b:ℚ) R (by exact_mod_cast ha)
    (by exact_mod_cast hab) hR
  have hl : R.length = k := by simp [R]
  have he : 2 * (List.range' a k).sum = k * (a + b) := by
    rw [range_sum_twice]
    congr 1
    dsimp [b]
    omega
  have hs : R.sum = ((k:ℚ) * ((a:ℚ)+(b:ℚ))) / 2 := by
    apply (eq_div_iff (by decide : (2:ℚ) ≠ 0)).2
    have ec : (2:ℚ) * ((List.range' a k).sum : ℚ) = (k:ℚ) * ((a:ℚ)+(b:ℚ)) := by exact_mod_cast he
    have hc : R.sum = ((List.range' a k).sum : ℚ) := by
      dsimp [R]
      generalize List.range' a k = xs
      induction xs with
      | nil => simp
      | cons n xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    rw [hc,mul_comm]
    exact ec
  rw [hl,hs] at h
  have hh : (R.map (fun x => 1/x)).sum = unitSum (List.range' a k) := by simp [R,unitSum,List.map_map,Function.comp_def]
  rw [hh] at h
  convert h using 1 <;> ring
#print axioms range_secant
end Erdos287
