module
public import APTransportAll
public import CellHeightCore
@[expose] public section
namespace Erdos287
/-- The reciprocal numerator's common factor with the first denominator
divides the product of pairwise common factors. -/
theorem triple_numerator_gcd_first (a b c : ℕ) :
    Nat.gcd a (b*c+a*(b+c)) ∣ Nat.gcd a b * Nat.gcd a c := by
  have h : Nat.gcd a (b*c+a*(b+c)) ∣ b*c := by
    have hd := Nat.gcd_dvd_right a (b*c+a*(b+c))
    exact (Nat.dvd_add_iff_left (show Nat.gcd a (b*c+a*(b+c)) ∣ a*(b+c) from dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)).mpr hd
  exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h) (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)

/-- The squared pairwise gcd product controls the entire cancellation
in the reciprocal sum of three denominators, not just its simple primes. -/
theorem triple_cancellation_dvd (a b c : ℕ) :
    Nat.gcd (a*b*c) (a*b+a*c+b*c) ∣
      (Nat.gcd a b * Nat.gcd a c * Nat.gcd b c)^2 := by
  let N := a*b+a*c+b*c
  have ha : Nat.gcd a N ∣ Nat.gcd a b * Nat.gcd a c := by
    have e : N=b*c+a*(b+c) := by dsimp [N]; rw [Nat.mul_add]; ac_rfl
    rw [e]; exact triple_numerator_gcd_first a b c
  have hb : Nat.gcd b N ∣ Nat.gcd b a * Nat.gcd b c := by
    have e : N=a*c+b*(a+c) := by dsimp [N]; rw [Nat.mul_add]; ac_rfl
    rw [e]; exact triple_numerator_gcd_first b a c
  have hc : Nat.gcd c N ∣ Nat.gcd c a * Nat.gcd c b := by
    have e : N=a*b+c*(a+b) := by dsimp [N]; rw [Nat.mul_add]; ac_rfl
    rw [e]; exact triple_numerator_gcd_first c a b
  have hg : Nat.gcd (a*b*c) N ∣ Nat.gcd (a*b) N * Nat.gcd c N := by
    rw [Nat.gcd_comm (a*b*c) N, Nat.gcd_comm (a*b) N, Nat.gcd_comm c N]
    exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have hg2 : Nat.gcd (a*b) N ∣ Nat.gcd a N * Nat.gcd b N := by
    rw [Nat.gcd_comm (a*b) N, Nat.gcd_comm a N, Nat.gcd_comm b N]
    exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have hd := dvd_trans hg (Nat.mul_dvd_mul (dvd_trans hg2 (Nat.mul_dvd_mul ha hb)) hc)
  rw [Nat.gcd_comm b a, Nat.gcd_comm c a, Nat.gcd_comm c b] at hd
  convert hd using 1 <;> rw [Nat.pow_two] <;> ac_rfl

#print axioms triple_cancellation_dvd
end Erdos287

namespace Erdos287
/-- Exact reduced denominator of the three-term reciprocal sum loses
at most the square of the product of pairwise gcds. -/
theorem triple_reduced_height (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a*b*c ≤ ((Nat.gcd a b * Nat.gcd a c * Nat.gcd b c)^2) * (unitSum [a,b,c]).den := by
  have hpos : ∀ d ∈ [a,b,c], 0<d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro d h
    rcases h with rfl|rfl|rfl <;> assumption
  have hd : denom [a,b,c] = a*b*c := by simp [denom]; ac_rfl
  have hn : numer [a,b,c] = a*b+a*c+b*c := by simp [numer,denom,Nat.mul_add]; ac_rfl
  rw [unitSum_divInt _ hpos, Rat.divInt_ofNat,
    ← Rat.normalize_eq_mkRat (Nat.ne_of_gt (denom_pos _ hpos)), Rat.normalize_eq]
  simp only [Int.natAbs_natCast]
  rw [hd,hn]
  let G := (a*b+a*c+b*c).gcd (a*b*c)
  have hG : G ∣ (Nat.gcd a b * Nat.gcd a c * Nat.gcd b c)^2 := by
    rw [show G = Nat.gcd (a*b*c) (a*b+a*c+b*c) by exact Nat.gcd_comm _ _]
    exact triple_cancellation_dvd a b c
  have hbound := Nat.le_of_dvd (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ ha)) (Nat.gcd_pos_of_pos_left _ hb))) hG
  change a*b*c ≤ _ * (a*b*c/G)
  calc
    a*b*c = G*(a*b*c/G) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hbound

theorem triple_span_height (a b c D : ℕ) (ha : 0<a)
    (hab : a<b) (hbc : b<c) (hD : c-a≤D) :
    a*b*c ≤ D^6*(unitSum [a,b,c]).den := by
  have h1 : Nat.gcd a b≤D := common_divisor_le_span a b _ D hab (by omega)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h2 : Nat.gcd a c≤D := common_divisor_le_span a c _ D (by omega) hD
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h3 : Nat.gcd b c≤D := common_divisor_le_span b c _ D hbc (by omega)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hp := Nat.pow_le_pow_left hg 2
  have he : (D*D*D)^2=D^6 := by ring
  rw [he] at hp
  exact (triple_reduced_height a b c ha (by omega) (by omega)).trans
    (Nat.mul_le_mul_right _ hp)

theorem triple_span_transport_height (a b c D L : ℕ) (ys : List ℕ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hD : c-a≤D)
    (hL : 0<L) (hy : ∀ d∈ys, 0<d ∧ d∣L)
    (he : unitSum ([a,b,c]++ys)=1) : a*b*c≤D^6*L := by
  have hd : (unitSum [a,b,c]).den∣L := by
    rw [split_reduced_den_equal [a,b,c] ys he]
    exact reduced_den_divides_common_multiple ys L hL
      (fun d hd => (hy d hd).1) (fun d hd => (hy d hd).2)
  exact (triple_span_height a b c D ha hab hbc hD).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hL hd))

#print axioms triple_reduced_height
#print axioms triple_span_height
#print axioms triple_span_transport_height
end Erdos287
