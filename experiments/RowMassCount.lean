module
public import RowSupportHeight
public import CoverLCM
@[expose] public section
namespace Erdos287
/-- For each nonempty top row the positive cleared numerator is at least p.
A lower cofactor bound B sharpens occupancy to p*B ≤ |row|*A.
Here A is any common multiple, in particular the row's LCM. -/
theorem row_mass_count (xs : List Nat) (p t A B : Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hA : 0<A)
    (hc : ∀ c∈quotientRow xs (p^(t+1)),c∣A)
    (hB : ∀ c∈quotientRow xs (p^(t+1)),B≤c)
    (hne : quotientRow xs (p^(t+1))≠[]) :
    p*B ≤ (quotientRow xs (p^(t+1))).length*A := by
  let r := quotientRow xs (p^(t+1))
  have hH : 0<p^(t+1) := Nat.pow_pos hp.pos
  have hr : ∀ c∈r,0<c := quotient_row_pos xs _ hH hpos
  have hprime : ∀ q,q∣p → 1<q → q<p → False := by
    intro q hq h1 h2
    rcases (Nat.dvd_prime hp).mp hq with h|h <;> omega
  have hd : p∣(r.map fun c=>A/c).sum := by
    simpa only [r,quotientRow,List.map_map,Function.comp_def] using
      top_layer_congruence p t A xs hp.one_lt hprime hpos he
        (fun d hm hv=>hc _ ((quotientRow_mem xs _ _ hH).mpr
          (by rwa [Nat.mul_comm,Nat.div_mul_cancel hv])))
  have hsum : 0<(r.map fun c=>A/c).sum := by
    cases hh : r with
    | nil => exact (hne hh).elim
    | cons c cs =>
      have hcp := hr c (by simp [hh])
      have hdiv := hc c (by change c∈r; rw [hh]; simp)
      have hq : 0<A/c := Nat.div_pos (Nat.le_of_dvd hA hdiv) hcp
      simp only [List.map_cons,List.sum_cons]
      omega
  have hbound (L : List Nat) (hL : ∀ c∈L,B≤c) :
      (L.map fun c=>A/c).sum*B ≤ L.length*A := by
    induction L with
    | nil => simp
    | cons c cs ih =>
      have hb := hL c (by simp)
      have hh := ih (fun d hd=>hL d (by simp [hd]))
      have hh' : A/c*B≤A := (Nat.mul_le_mul_left _ hb).trans (Nat.div_mul_le_self A c)
      simp only [List.map_cons,List.sum_cons,List.length_cons,add_mul]
      omega
  exact (Nat.mul_le_mul_right B (Nat.le_of_dvd hsum hd)).trans (hbound r hB)
theorem row_lcm_mass_count (xs : List Nat) (p t B : Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hB : ∀ c∈quotientRow xs (p^(t+1)),B≤c)
    (hne : quotientRow xs (p^(t+1))≠[]) :
    p*B ≤ (quotientRow xs (p^(t+1))).length*listLCM (quotientRow xs (p^(t+1))) := by
  apply row_mass_count xs p t _ B hp hpos he
  · exact listLCM_pos _ (quotient_row_pos xs _ (Nat.pow_pos hp.pos) hpos)
  · exact fun c hc=>dvd_listLCM _ c hc
  · exact hB
  · exact hne
#print axioms row_mass_count
#print axioms row_lcm_mass_count
end Erdos287
