module

public import DyadicCarryCount
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section


namespace Erdos287

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def dyadicOddPart (d : Nat) := d / 2 ^ padicValNat 2 d

private theorem dyadic_odd_part_odd (d : Nat) (hd : d ≠ 0) : dyadicOddPart d % 2 = 1 := by
  by_contra hh
  have h : 2 ∣ dyadicOddPart d := Nat.dvd_of_mod_eq_zero (by omega)
  apply pow_succ_multiplicity_not_dvd (p := 2) hd
  rw [pow_succ]
  exact Nat.mul_dvd_of_dvd_div (pow_multiplicity_dvd 2 d) (by simpa [dyadicOddPart, Nat.padicValNat_def] using h)

private theorem odd_part_product_odd (xs : List Nat) (hp : ∀ d ∈ xs, 0 < d) :
    (xs.map dyadicOddPart).prod % 2 = 1 := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [Nat.mul_mod, dyadic_odd_part_odd a (by have := hp a (by simp); omega),
      ih (fun d hd => hp d (by simp [hd]))]

private theorem member_odd_part_dvd (xs : List Nat) (d : Nat) (hd : d ∈ xs) :
    dyadicOddPart d ∣ (xs.map dyadicOddPart).prod := by
  induction xs with
  | nil => simp at hd
  | cons a as ih =>
    simp only [List.mem_cons] at hd
    simp only [List.map_cons,List.prod_cons]
    rcases hd with rfl | hd
    · exact Nat.dvd_mul_right _ _
    · exact dvd_trans (ih hd) (Nat.dvd_mul_left _ _)

/-- The three-layer parity rule with the canonical valuations and odd parts.
No decomposition or weights are inputs. -/
theorem dyadic_canonical_carry (k : Nat) (xs : List Nat)
    (hk : 3 ≤ k) (hg : smallGaps xs) (hp : ∀ d ∈ xs, 0 < d)
    (hmax : ∀ d ∈ xs, d < 4*2^k)
    (he : numer xs = denom xs) :
    let x : Nat := if 2^k ∈ xs then 1 else 0
    let pos := layerCount xs (fun d => decide (k-padicValNat 2 d = 1 ∧ dyadicOddPart d%4=1))
    let neg := layerCount xs (fun d => decide (k-padicValNat 2 d = 1 ∧ dyadicOddPart d%4=3))
    let C := layerCount xs (fun d => decide (k-padicValNat 2 d = 2))
    ((pos:Int)-neg)%2=0 ∧ (C:Int)%2=((x:Int)+((pos:Int)-neg)/2)%2 := by
  have hP : 0 < 2^k := by positivity
  have hcap : 4*2^k-1 < 4*2^k := by omega
  have hb (d : Nat) (hd : d ∈ xs) : d ≤ 4*2^k-1 := by have := hmax d hd; omega
  have hpair := dyadic_first_third_together k (4*2^k-1) (by omega) (by omega) xs hg hp he hb
  have hval (d : Nat) (hd : d ∈ xs) : padicValNat 2 d ≤ k := by
    by_contra! hbad
    have hdiv := (multiplicity_dvd_iff_le (p:=2) (a:=d) (n:=k+1) (by have := hp d hd; omega)).mpr (by simpa [Nat.padicValNat_def] using hbad)
    rw [pow_succ] at hdiv
    obtain ⟨j,hj⟩ := hdiv
    have hj1 : j = 1 := by
      have hlt : (2^k*2)*j < (2^k*2)*2 := by
        rw [← hj, show (2^k*2)*2 = 4*2^k by omega]
        exact hmax d hd
      have := Nat.lt_of_mul_lt_mul_left hlt
      have hn : j ≠ 0 := by intro hz; simp [hz] at hj; exact (Nat.ne_of_gt (hp d hd)) hj
      omega
    apply hpair.2.1
    simpa [hj,hj1,Nat.mul_comm] using hd
  let A := (xs.map dyadicOddPart).prod
  let s := fun d => 2 ^ padicValNat 2 d
  let h := fun d => 2 ^ (k - padicValNat 2 d)
  have hdata : ∀ d ∈ xs, d = s d*dyadicOddPart d ∧ 2^k = s d*h d ∧
      dyadicOddPart d%2=1 ∧ dyadicOddPart d ∣ A := by
    intro d hd
    refine ⟨?_, ?_, dyadic_odd_part_odd d (by have := hp d hd; omega), member_odd_part_dvd xs d hd⟩
    · simpa [s, dyadicOddPart, Nat.padicValNat_def] using (Nat.mul_div_cancel' (pow_multiplicity_dvd 2 d)).symm
    · dsimp [s,h]
      rw [← pow_add, Nat.add_sub_of_le (hval d hd)]
  have hkind : ∀ d ∈ xs, h d = 1 ∨ h d = 2 ∨ h d = 4 ∨ h d%8=0 := by
    intro d _
    dsimp [h]
    generalize k - padicValNat 2 d = e
    by_cases e0 : e=0
    · simp [e0]
    by_cases e1 : e=1
    · simp [e1]
    by_cases e2 : e=2
    · simp [e2]
    right; right; right
    have eq : e = (e-3)+3 := by omega
    rw [eq,pow_add,Nat.mul_comm]
    exact Nat.mul_mod_right _ _
  have carry := dyadic_capped_carry k (4*2^k-1) A xs s h dyadicOddPart hk hcap 
    (odd_part_product_odd xs hp) (fun _ _ => by dsimp [s]; positivity) hdata hkind hg hp
    (fun d hd => by have := hmax d hd; omega) he
  have eh1 (e : Nat) : (2:Nat)^e = 2 ↔ e = 1 := by
    change (2:Nat)^e = 2^1 ↔ e = 1
    exact (pow_right_strictMono₀ (by decide : 1 < (2:Nat))).injective.eq_iff
  have eh2 (e : Nat) : (2:Nat)^e = 4 ↔ e = 2 := by
    change (2:Nat)^e = 2^2 ↔ e = 2
    exact (pow_right_strictMono₀ (by decide : 1 < (2:Nat))).injective.eq_iff
  simpa only [h,eh1,eh2] using carry

#print axioms dyadic_canonical_carry

end Erdos287
