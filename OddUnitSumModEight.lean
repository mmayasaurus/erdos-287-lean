module

public import ResidueExperiment

@[expose] public section

namespace Erdos287

theorem odd_square_mod8 (d : Nat) (ho : d % 2 = 1) :
    (d*d)%8 = 1 := by
  have hm := Nat.mod_lt d (by decide : 0 < 8)
  have hp : d%8%2 = 1 := by omega
  have hr : d%8 = 1 ∨ d%8 = 3 ∨ d%8 = 5 ∨ d%8 = 7 := by omega
  rw [Nat.mul_mod d d 8]
  rcases hr with h|h|h|h <;> rw [h] <;> decide

private theorem odd_sum_mul_mod8 (D : Nat) (xs : List Nat) :
    ((xs.map (fun d => D*d)).sum)%8 = (D*xs.sum)%8 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [Nat.add_mod (D*a) _, Nat.add_mod (D*a) (D*as.sum), ih]

private theorem sum_mod8_map_eq (f g : Nat → Nat) (xs : List Nat)
    (h : ∀ d ∈ xs, f d % 8 = g d % 8) :
    (xs.map f).sum % 8 = (xs.map g).sum % 8 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_mod (f a) _, Nat.add_mod (g a) _, h a (by simp)]
    rw [ih (by intro b hb; exact h b (by simp [hb]))]

/-- For a sum of one using only odd denominators, the denominators
themselves sum to 1 modulo 8. This is a necessary condition at every scale. -/
theorem odd_denominators_sum_mod8 (xs : List Nat)
    (ho : ∀ d ∈ xs, d%2=1) (he : numer xs = denom xs) :
    xs.sum % 8 = 1 := by
  let D := denom xs
  have hpos : ∀ d ∈ xs, 0 < d := fun d hm => by have := ho d hm; omega
  have hd : ∀ d ∈ xs, d ∣ D := by
    dsimp [D]
    clear he hpos ho
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro d hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (ih d ht) a
  have hDodd : D%2=1 := by
    dsimp [D]
    clear hd hpos he D
    induction xs with
    | nil => decide
    | cons a as ih =>
      simp only [denom]
      rw [Nat.mul_mod,ho a (by simp),ih (by intro d hm; exact ho d (by simp [hm]))]
  have hqs : ∀ d ∈ xs, (D/d)%8 = (D*d)%8 := by
    intro d hm
    have h1 := odd_square_mod8 d (ho d hm)
    have hmuld := Nat.div_mul_cancel (hd d hm)
    calc
      (D/d)%8 = ((D/d)*(d*d))%8 := by
        rw [Nat.mul_mod (D/d) (d*d) 8, h1,Nat.mul_one,Nat.mod_mod]
      _ = (D*d)%8 := by rw [← Nat.mul_assoc,hmuld]
  have hsum := sum_div_eq_of_cleared D xs hpos hd he
  have hcross := sum_mod8_map_eq (fun d => D/d) (fun d => D*d) xs hqs
  rw [hsum, odd_sum_mul_mod8 D xs] at hcross
  have hDsq := odd_square_mod8 D hDodd
  calc
    xs.sum % 8 = ((D*D)*xs.sum)%8 := by rw [Nat.mul_mod, hDsq,Nat.one_mul,Nat.mod_mod]
    _ = (D*(D*xs.sum))%8 := by rw [Nat.mul_assoc]
    _ = (D*D)%8 := by rw [Nat.mul_mod D (D*xs.sum) 8, ← hcross, ← Nat.mul_mod]
    _ = 1 := hDsq

private theorem odd_walk_sum (a : Nat) (xs : List Nat)
    (ha : a%2=1) (ho : ∀ d ∈ a::xs, d%2=1)
    (hg : smallGaps (a::xs)) :
    (a::xs).sum = (xs.length+1)*(a+xs.length) := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hab,hgap,hrest⟩ := hg
    have hb := ho b (by simp)
    have hb' : b = a+2 := by omega
    have hsum := ih b hb (by intro d hm; exact ho d (by simp [hm])) hrest
    simp only [List.sum_cons,List.length_cons] at *
    rw [hsum, hb']
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

/-- An all-odd gap-at-most-two representation must start at 1 mod 8. -/
theorem odd_walk_first_mod8 (a : Nat) (xs : List Nat)
    (ho : ∀ d ∈ a::xs, d%2=1) (hg : smallGaps (a::xs))
    (he : numer (a::xs) = denom (a::xs)) : a%8 = 1 := by
  let n := xs.length+1
  have h := odd_denominators_sum_mod8 (a::xs) ho he
  have hw := odd_walk_sum a xs (ho _ (by simp)) ho hg
  rw [hw] at h
  change (n*(a+xs.length))%8=1 at h
  have ho' : n%2=1 := by
    have h₂ : (n*(a+xs.length))%2=1 := by omega
    rw [Nat.mul_mod n (a+xs.length) 2] at h₂
    by_cases hz : n%2=0
    · simp [hz] at h₂
    · omega
  have hs := odd_square_mod8 n ho'
  have hmul : (a+xs.length)%8 = n%8 := by
    calc
      (a+xs.length)%8 = ((n*n)*(a+xs.length))%8 := by
        rw [Nat.mul_mod,hs,Nat.one_mul,Nat.mod_mod]
      _ = (n*(n*(a+xs.length)))%8 := by rw [Nat.mul_assoc]
      _ = n%8 := by rw [Nat.mul_mod n (n*(a+xs.length)) 8,h,Nat.mul_one,Nat.mod_mod]
  dsimp [n] at hmul
  omega

#print axioms odd_walk_first_mod8
#print axioms odd_denominators_sum_mod8
end Erdos287
