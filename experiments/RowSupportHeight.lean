module
public import UniformCofactorRow
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

theorem denom_mem_dvd (xs : List Nat) (d : Nat) (h : d∈xs) : d∣denom xs := by
  induction xs with
  | nil => simp at h
  | cons a ys ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hm) _

theorem denom_le_pow (xs : List Nat) (K : Nat) (h : ∀ d∈xs,d≤K) :
    denom xs ≤ K^xs.length := by
  induction xs with
  | nil => simp [denom]
  | cons a ys ih =>
    simp only [denom,List.length_cons,pow_succ]
    rw [Nat.mul_comm (K^ys.length) K]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun d hd=>h d (by simp [hd])))

theorem numer_pos_nonempty (xs : List Nat) (hpos : ∀ d∈xs,0<d) (h : xs≠[]) :
    0<numer xs := by
  cases xs with
  | nil => contradiction
  | cons a ys =>
    have hd := denom_pos ys (fun d hd=>hpos d (by simp [hd]))
    simp only [numer]
    omega

/-- The unreduced positive numerator of t terms bounded by K
cannot exceed t*K^(t-1). This avoids enumerating masks. -/
theorem numer_le_support_pow (xs : List Nat) (K : Nat) (h : ∀ d∈xs,d≤K) :
    numer xs ≤ xs.length * K^(xs.length-1) := by
  induction xs with
  | nil => simp [numer]
  | cons a ys ih =>
    have ha := h a (by simp)
    have hy : ∀ d∈ys,d≤K := fun d hd=>h d (by simp [hd])
    have hd := denom_le_pow ys K hy
    cases ys with
    | nil => simp [numer,denom]
    | cons b zs =>
      have hn : a*numer (b::zs) ≤ K*((b::zs).length*K^((b::zs).length-1)) :=
        Nat.mul_le_mul ha (ih hy)
      simp only [List.length_cons,Nat.add_sub_cancel] at hn hd ⊢
      simp only [numer] at ⊢
      rw [pow_succ] at hd ⊢
      calc
        denom (b::zs)+a*numer (b::zs) ≤ K^zs.length*K+K*((zs.length+1)*K^zs.length) := Nat.add_le_add hd hn
        _ = (zs.length+1+1)*(K^zs.length*K) := by ring

theorem quotient_row_pos (xs : List Nat) (H : Nat) (hH : 0<H)
    (hpos : ∀ d∈xs,0<d) : ∀ c∈quotientRow xs H,0<c := by
  intro c hc
  have hm := (quotientRow_mem xs H c hH).mp hc
  have h := hpos _ hm
  exact Nat.pos_of_ne_zero (fun hz=>by simp [hz] at h)

theorem row_numerator_dvd (xs : List Nat) (p t : Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    : p∣numer (quotientRow xs (p^(t+1))) := by
  let H := p^(t+1)
  let r := quotientRow xs H
  have hH : 0<H := Nat.pow_pos hp.pos
  have hrpos : ∀ c∈r,0<c := by
    intro c hc
    have hm := (quotientRow_mem xs H c hH).mp hc
    have h := hpos _ hm
    exact Nat.pos_of_ne_zero (fun hz=>by simp [hz] at h)
  have hprime : ∀ q,q∣p→1<q→q<p→False := by
    intro q hq h1 h2
    rcases (Nat.dvd_prime hp).mp hq with h|h <;> omega
  have hd : ∀ d∈xs,H∣d→d/H∣denom r := by
    intro d hm hv
    apply denom_mem_dvd r
    apply (quotientRow_mem xs H (d/H) hH).mpr
    rwa [Nat.mul_comm,Nat.div_mul_cancel hv]
  have hs0 := top_layer_congruence p t (denom r) xs hp.one_lt hprime hpos he hd
  have hs : p∣(r.map (fun c=>denom r/c)).sum := by
    simpa only [r,quotientRow,List.map_map,Function.comp_def,H] using hs0
  have hc := common_multiple_cross (denom r) r (fun d hm=>denom_mem_dvd r d hm)
  have hnum : (r.map (fun c=>denom r/c)).sum=numer r :=
    Nat.eq_of_mul_eq_mul_left (denom_pos r hrpos) hc
  rw [hnum] at hs
  exact hs

theorem row_support_height (xs : List Nat) (p t K : Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hK : ∀ c∈quotientRow xs (p^(t+1)),c≤K)
    (hne : quotientRow xs (p^(t+1))≠[]) :
    p ≤ (quotientRow xs (p^(t+1))).length * K^((quotientRow xs (p^(t+1))).length-1) := by
  have hd := row_numerator_dvd xs p t hp hpos he
  have hpos' := quotient_row_pos xs (p^(t+1)) (Nat.pow_pos hp.pos) hpos
  exact (Nat.le_of_dvd (numer_pos_nonempty _ hpos' hne) hd).trans (numer_le_support_pow _ K hK)

/-- If a row has too few available sites for its numerator to reach p,
then every one of its sites is omitted. -/
theorem row_support_height_empty (xs : List Nat) (p t K T : Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hK : ∀ c∈quotientRow xs (p^(t+1)),c≤K) (hKpos : 0<K)
    (hT : (quotientRow xs (p^(t+1))).length≤T)
    (hbig : T*K^(T-1)<p) :
    quotientRow xs (p^(t+1))=[] := by
  by_contra hne
  have hp' := row_support_height xs p t K hp hpos he hK hne
  have hb : (quotientRow xs (p^(t+1))).length*K^((quotientRow xs (p^(t+1))).length-1) ≤ T*K^(T-1) := by
    apply Nat.mul_le_mul hT
    exact Nat.pow_le_pow_right hKpos (Nat.sub_le_sub_right hT 1)
  omega

/-- A concrete prime-137 layer with cofactors at most 5 cannot use
only 1, 2, or 3 of them; no table of residues is needed. -/
theorem row137_support_four (xs : List Nat) (t : Nat)
    (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hK : ∀ c∈quotientRow xs (137^(t+1)),c≤5)
    (hne : quotientRow xs (137^(t+1))≠[]) :
    4≤(quotientRow xs (137^(t+1))).length := by
  by_contra hn
  have hT : (quotientRow xs (137^(t+1))).length≤3 := by omega
  exact hne (row_support_height_empty xs 137 t 5 3 (by decide) hpos he hK (by decide) hT (by decide))

/-- Strictly increasing positive cofactors are pointwise dominated
by the consecutive list of the same cardinality ending at K. -/
theorem sorted_cofactor_head_le (a K : Nat) (ys : List Nat)
    (ho : (a::ys).Pairwise (· < ·)) (hK : ∀ d∈a::ys,d≤K) :
    a+ys.length≤K := by
  induction ys generalizing a with
  | nil => simpa using hK a (by simp)
  | cons b zs ih =>
    have h1 := (List.pairwise_cons.mp ho).1 b (by simp)
    have h2 := ih b (List.pairwise_cons.mp ho).2 (fun d hd=>hK d (by simp [hd]))
    simp only [List.length_cons]
    omega

/-- Upper bound using the t largest distinct possible cofactors,
rather than replacing all of them by K. -/
theorem sorted_cofactor_height (xs : List Nat) (K : Nat)
    (ho : xs.Pairwise (· < ·)) (hK : ∀ d∈xs,d≤K) :
    denom xs≤denom (List.range' (K+1-xs.length) xs.length) ∧
    numer xs≤numer (List.range' (K+1-xs.length) xs.length) := by
  induction xs with
  | nil => simp [denom,numer]
  | cons a ys ih =>
    have hh := sorted_cofactor_head_le a K ys ho hK
    obtain ⟨hd,hn⟩ := ih (List.pairwise_cons.mp ho).2 (fun d hd=>hK d (by simp [hd]))
    have hA : a≤K+1-(a::ys).length := by simp; omega
    have hE : K+1-(a::ys).length+1=K+1-ys.length := by simp; omega
    simp only [List.length_cons,List.range'_succ,denom,numer]
    have hE' : K+1-(ys.length+1)+1=K+1-ys.length := hE
    rw [hE']
    exact ⟨Nat.mul_le_mul hA hd,Nat.add_le_add hd (Nat.mul_le_mul hA hn)⟩

/-- Stronger distinct-cofactor bound, now connected to the actual
unit-fraction counterexample constraints, at arbitrary prime-power scale. -/
theorem row_support_height_sharp (xs : List Nat) (p t K : Nat)
    (hp : p.Prime) (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (he : numer xs=denom xs)
    (hK : ∀ c∈quotientRow xs (p^(t+1)),c≤K)
    (hne : quotientRow xs (p^(t+1))≠[]) :
    let r := quotientRow xs (p^(t+1))
    p≤numer (List.range' (K+1-r.length) r.length) := by
  dsimp only
  have hd := row_numerator_dvd xs p t hp hpos he
  have hh := Nat.le_of_dvd (numer_pos_nonempty _
    (quotient_row_pos xs _ (Nat.pow_pos hp.pos) hpos) hne) hd
  exact hh.trans (sorted_cofactor_height _ K (quotientRow_ordered xs _ (Nat.pow_pos hp.pos) hg) hK).2

/-- The sharper bound excludes a three-site support where the
coarse K-power bound does not (3*5^2 = 75, but the distinct bound is 47). -/
theorem row61_support_four (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hK : ∀ c∈quotientRow xs (61^(t+1)),c≤5)
    (hne : quotientRow xs (61^(t+1))≠[]) :
    4≤(quotientRow xs (61^(t+1))).length := by
  have h := row_support_height_sharp xs 61 t 5 (by decide) hg hpos he hK hne
  dsimp only at h
  by_contra hf
  have hn : (quotientRow xs (61^(t+1))).length < 4 := by omega
  interval_cases heq : (quotientRow xs (61^(t+1))).length <;>
    norm_num [List.range',numer,denom] at h

#print axioms row61_support_four
#print axioms row_support_height_sharp
#print axioms row_numerator_dvd
#print axioms sorted_cofactor_height
#print axioms row_support_height_empty
#print axioms row137_support_four
#print axioms numer_le_support_pow
#print axioms row_support_height
end Erdos287
