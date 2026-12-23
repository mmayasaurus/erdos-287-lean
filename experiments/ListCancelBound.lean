module
public import ListHeight
@[expose] public section
namespace Erdos287
/-- For an arbitrary list with each pairwise gcd bounded by D,
each individual site's gcd with the cleared numerator is ≤ D^(k-1).
We prove the stronger divisibility by the product of its pairwise gcds. -/
theorem gcd_numer_split_dvd (a : ℕ) (xs ys : List ℕ) :
    Nat.gcd a (numer (xs++a::ys)) ∣ ((xs++ys).map (Nat.gcd a)).prod := by
  have hn : numer (xs++a::ys) =
      denom (xs++ys) + a*numer (xs++ys) := by
    rw [numer_append xs (a::ys),numer_append xs ys,denom_append xs ys]
    simp only [numer,denom,Nat.mul_add,Nat.add_mul]
    ac_rfl
  change Nat.gcd a (numer (xs++a::ys)) ∣ _
  rw [hn]
  exact gcd_numer_cons_dvd_pairwise a (xs++ys)

theorem list_gcd_numer_each_le (D a : ℕ) (xs : List ℕ) (ha : a∈xs)
    (hD : 0<D) (h : xs.Pairwise (fun a b => Nat.gcd a b≤D)) (ha0 : 0<a) :
    Nat.gcd a (numer xs) ≤ D^(xs.length-1) := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
  have hdiv := gcd_numer_split_dvd a pre post
  have hpos : 0 < ((pre++post).map (Nat.gcd a)).prod := by
    induction pre++post with
    | nil => simp
    | cons b L ih => simp only [List.map_cons,List.prod_cons];exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha0) ih
  have hg : ∀ b∈pre++post, Nat.gcd a b≤D := by
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · have hh := (List.pairwise_append.mp h).2.2 b hb a (by simp)
      rwa [Nat.gcd_comm] at hh
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 _ hb
  have hh := (Nat.le_of_dvd hpos hdiv).trans (map_gcd_product_le a D _ hg)
  have hlen : (pre++post).length=(pre++a::post).length-1 := by simp
  rw [hlen] at hh
  exact hh

#print axioms gcd_numer_split_dvd
#print axioms list_gcd_numer_each_le
end Erdos287

namespace Erdos287
/-- Entire cancellation is ≤ D^(k(k-1)), independent of the scale
of a bounded-width list. -/
theorem list_cancellation_bound (D : ℕ) (xs : List ℕ)
    (hD : 0<D) (hpos : ∀ a∈xs, 0<a)
    (h : xs.Pairwise (fun a b => Nat.gcd a b≤D)) :
    Nat.gcd (denom xs) (numer xs) ≤ D^((xs.length-1)*xs.length) := by
  have hr := gcd_denom_mul_dvd xs (numer xs)
  have hG (L : List ℕ) (N : ℕ) (hp : ∀ a∈L,0<a) :
      0 < (L.map (fun a => Nat.gcd a N)).prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (hp a (by simp))) (ih
        (fun b hb => hp b (by simp [hb])))
  have hP := hG xs (numer xs) hpos
  have hh : ∀ a∈xs, Nat.gcd a (numer xs) ≤ D^(xs.length-1) := fun a ha =>
    list_gcd_numer_each_le D a xs ha hD h (hpos a ha)
  have hprod (L : List ℕ) (f : ℕ→ℕ) (B : ℕ) (hh : ∀ a∈L,f a≤B) :
      (L.map f).prod ≤ B^L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_comm (B^L.length)]
      exact Nat.mul_le_mul (hh a (by simp)) (ih (fun b hb => hh b (by simp [hb])))
  have hb := (Nat.le_of_dvd hP hr).trans (hprod xs (fun a => Nat.gcd a (numer xs)) _ hh)
  rwa [← Nat.pow_mul] at hb

theorem list_reduced_height (D : ℕ) (xs : List ℕ)
    (hD : 0<D) (hpos : ∀ a∈xs, 0<a)
    (h : xs.Pairwise (fun a b => Nat.gcd a b≤D)) :
    denom xs ≤ D^((xs.length-1)*xs.length)*(unitSum xs).den := by
  have hb := list_cancellation_bound D xs hD hpos h
  rw [Nat.gcd_comm] at hb
  rw [unitSum_divInt _ hpos, Rat.divInt_ofNat,
    ← Rat.normalize_eq_mkRat (Nat.ne_of_gt (denom_pos _ hpos)), Rat.normalize_eq]
  simp only [Int.natAbs_natCast]
  calc
    denom xs = (numer xs).gcd (denom xs)*(denom xs/(numer xs).gcd (denom xs)) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hb

#print axioms list_cancellation_bound
#print axioms list_reduced_height
end Erdos287
