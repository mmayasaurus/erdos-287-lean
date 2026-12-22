module

public import CofactorResidue
public import Window

@[expose] public section


namespace Erdos287

private theorem pairwise_div_filter (xs : List Nat) (H : Nat)
    (ho : xs.Pairwise (· < ·)) :
    ((xs.filter (fun d => decide (H ∣ d))).map (fun d => d/H)).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  have hf := List.Pairwise.filter (fun d => decide (H ∣ d)) ho
  apply hf.imp_of_mem
  intro a b ha hb hab
  have had : H ∣ a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hbd : H ∣ b := of_decide_eq_true (List.mem_filter.mp hb).2
  apply Nat.lt_of_not_ge
  intro h
  have hh := Nat.mul_le_mul_right H h
  rw [Nat.div_mul_cancel hbd, Nat.div_mul_cancel had] at hh
  omega

theorem sorted_subset_sublist {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.Sublist.slnil
    | cons a as => exact False.elim (by simpa using hs a (by simp))
  | cons b bs ih =>
    obtain ⟨hb,hbs⟩ := List.pairwise_cons.mp hy
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a as =>
      obtain ⟨ha,has⟩ := List.pairwise_cons.mp hx
      by_cases e : a = b
      · subst a
        apply List.Sublist.cons_cons
        apply ih has hbs
        intro x hm
        rcases List.mem_cons.mp (hs x (List.mem_cons_of_mem _ hm)) with he | hm'
        · exact False.elim (Nat.ne_of_lt (ha x hm) he.symm)
        · exact hm'
      · apply List.Sublist.cons
        apply ih hx hbs
        have hab : b < a := by
          rcases List.mem_cons.mp (hs a (by simp)) with he | hm
          · exact False.elim (e he)
          · exact hb _ hm
        intro x hm
        rcases List.mem_cons.mp (hs x hm) with he | hm'
        · exfalso
          rcases List.mem_cons.mp hm with rfl | hm
          · exact e he
          · have hh := ha x hm
            omega
        · exact hm'

/-- A small-gap list with a bounded maximum needs no separate sublist certificate. -/
theorem absent_of_initial_cofactor_residue (p t A c K : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d < (K+1)*p^(t+1))
    (weights : ∀ k ∈ List.range' 1 K, k ∣ A)
    (cert : ∀ ks ∈ choices (List.range' 1 K), p ∣ (ks.map (fun k => A/k)).sum → c ∉ ks) :
    p^(t+1)*c ∉ xs := by
  let H := p^(t+1)
  have hpH : 0 < H := Nat.pow_pos (by omega)
  have cover (d : Nat) (hd : d ∈ xs) (hv : H ∣ d) : d/H ∈ List.range' 1 K := by
    have hlt : d/H < K+1 := (Nat.div_lt_iff_lt_mul hpH).mpr (hmax d hd)
    have hgt := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hv) hpH
    exact List.mem_range'.mpr ⟨d/H-1,by omega,by omega⟩
  apply absent_of_cofactor_residue p t A c xs (List.range' 1 K) hp prime hpos he cover weights cert
  apply sorted_subset_sublist
  · exact pairwise_div_filter xs H (smallGaps_ordered _ hg)
  · simpa using List.pairwise_lt_range' (s := 1) (n := K)
  · intro k hk
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hd
    exact cover d hm (of_decide_eq_true hv)

#print axioms absent_of_initial_cofactor_residue
end Erdos287
