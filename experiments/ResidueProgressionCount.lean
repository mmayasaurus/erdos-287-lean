import JointSieveReserveBound
open scoped BigOperators
namespace Erdos287

/-- Exact cardinality of one residue in an initial segment. -/
theorem residue_progression_card (X D s:ℕ) (hD:0<D) (hs:s<D) :
    ((Finset.range X).filter (fun i=>i%D=s)).card=X/D+(if s<X%D then 1 else 0) := by
  classical
  let K:=X/D+(if s<X%D then 1 else 0)
  let f:=fun j:ℕ=>j*D+s
  have hX:=Nat.div_add_mod' X D
  have ht:=Nat.mod_lt X hD
  have hiff (j:ℕ):f j<X ↔ j<K := by
    dsimp [f,K]
    split_ifs with h
    · constructor
      · intro hj
        by_contra! hl
        have hm:=Nat.mul_le_mul_right D hl
        rw [Nat.add_mul,one_mul] at hm
        omega
      · intro hj
        have hm:=Nat.mul_le_mul_right D (show j≤X/D by omega)
        omega
    · constructor
      · intro hj
        by_contra! hl
        have hm:=Nat.mul_le_mul_right D hl
        simp only [add_zero] at hm
        omega
      · intro hj
        have hm:=Nat.mul_le_mul_right D (show j+1≤X/D by omega)
        rw [Nat.add_mul,one_mul] at hm
        omega
  have he:(Finset.range X).filter (fun i=>i%D=s)=(Finset.range K).image f:=by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,him⟩:=Finset.mem_filter.mp hi
      have hid:f (i/D)=i:=by dsimp [f];rw [←him,Nat.mul_comm];exact Nat.div_add_mod i D
      exact Finset.mem_image.mpr ⟨i/D,Finset.mem_range.mpr ((hiff _).mp (by rw [hid];exact Finset.mem_range.mp hi)),hid⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hiff _).mpr (Finset.mem_range.mp hj)),?_⟩
      simp [f,Nat.add_mod,Nat.mod_eq_of_lt hs]
  rw [he,Finset.card_image_of_injective,Finset.card_range]
  intro j k hj
  dsimp [f] at hj
  exact Nat.eq_of_mul_eq_mul_right hD (by omega)

theorem residue_progression_error (X D s:ℕ) (hD:0<D) (hs:s<D) :
    |(((Finset.range X).filter (fun i=>i%D=s)).card:ℚ)-(X:ℚ)/D|<1 := by
  rw [residue_progression_card X D s hD hs]
  have hX:=Nat.div_add_mod X D
  have ht:=Nat.mod_lt X hD
  have hDq:0<(D:ℚ):=by exact_mod_cast hD
  have hXq:(X:ℚ)=D*(X/D:ℕ)+ (X%D:ℕ):=by exact_mod_cast hX.symm
  have hrem: (0:ℚ)≤(X%D:ℕ) ∧ ((X%D:ℕ):ℚ)<D:=⟨by positivity,by exact_mod_cast ht⟩
  have he:(X:ℚ)/D=(X/D:ℕ)+((X%D:ℕ):ℚ)/D:=by
    apply (div_eq_iff (ne_of_gt hDq)).mpr
    rw [hXq]
    field_simp
  rw [he]
  split_ifs with h
  · push_cast
    have ht0:0<X%D:=by omega
    have hh: (0:ℚ)<((X%D:ℕ):ℚ)/D:=div_pos (by exact_mod_cast ht0) hDq
    have hh':((X%D:ℕ):ℚ)/D<1:=(div_lt_one hDq).mpr hrem.2
    rw [abs_lt]
    constructor <;> linarith
  · push_cast
    have hh: (0:ℚ)≤((X%D:ℕ):ℚ)/D:=div_nonneg hrem.1 hDq.le
    have hh':((X%D:ℕ):ℚ)/D<1:=(div_lt_one hDq).mpr hrem.2
    rw [abs_lt]
    constructor <;> linarith
#print axioms residue_progression_card
#print axioms residue_progression_error
end Erdos287
