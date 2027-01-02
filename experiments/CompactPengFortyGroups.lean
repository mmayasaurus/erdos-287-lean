import CompactPengActualPairCount
import CompactPeng145TightenedDimension

/-! Finite Cauchy-Schwarz selection, adapted from Xuyang Peng,
Erdos287/Moments.lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef
(Apache-2.0), with a variable number of groups. -/
namespace Erdos287.CompactPole
noncomputable section
/-- Groups containing a positive count. -/
def hitGroups {G : ℕ} (X : Fin G → ℝ) : Finset (Fin G) :=
  Finset.univ.filter (fun g => 0 < X g)

/-- First moment of the total count over all groups. -/
def groupFirstMoment {α : Type*} {G : ℕ} (t : Finset α) (w : α → ℝ)
    (X : α → Fin G → ℝ) : ℝ :=
  ∑ n ∈ t, w n * ∑ g, X n g

/-- Sum of the second moments within individual groups. -/
def groupSecondMoment {α : Type*} {G : ℕ} (t : Finset α) (w : α → ℝ)
    (X : α → Fin G → ℝ) : ℝ :=
  ∑ n ∈ t, w n * ∑ g, X n g ^ 2

/-- Weighted finite Cauchy-Schwarz, with the weight kept outside the square. -/
theorem weighted_sum_sq_le {α : Type*} (t : Finset α) (w Y : α → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) :
    (∑ n ∈ t, w n * Y n) ^ 2 ≤ (∑ n ∈ t, w n) * ∑ n ∈ t, w n * Y n ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t hw
    (fun n hn => mul_nonneg (hw n hn) (sq_nonneg (Y n)))
  intro n hn
  exact le_of_eq (by ring)

/-- The square of a sum is bounded by its number of positive terms times its second moment. -/
theorem group_sum_sq_le_hits_mul_second {G : ℕ} (X : Fin G → ℝ)
    (hX : ∀ g, 0 ≤ X g) :
    (∑ g, X g) ^ 2 ≤ ((hitGroups X).card : ℝ) * ∑ g, X g ^ 2 := by
  classical
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := X) (f := fun g => if 0 < X g then (1 : ℝ) else 0)
    (g := fun g => X g ^ 2)
    (by intros; positivity) (by intros; positivity) (by
      intro g hg
      split_ifs with hpos
      · simp
      · have hz : X g = 0 := le_antisymm (le_of_not_gt hpos) (hX g)
        simp [hz])
  simpa [hitGroups, Finset.sum_filter] using h

/-- Finite weighted moments force an occupied group count above `q`. -/
theorem exists_many_hit_groups_of_moments {α : Type*} {G : ℕ}
    (t : Finset α) (w : α → ℝ) (X : α → Fin G → ℝ) (q : ℕ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hgap : (q : ℝ) * (∑ n ∈ t, w n) * groupSecondMoment t w X <
      groupFirstMoment t w X ^ 2) :
    ∃ n ∈ t, q + 1 ≤ (hitGroups (X n)).card := by
  classical
  by_contra h
  have hcard : ∀ n ∈ t, (hitGroups (X n)).card ≤ q := by
    intro n hn
    have hh : ¬ q + 1 ≤ (hitGroups (X n)).card := fun hq => h ⟨n, hn, hq⟩
    omega
  have hmass : 0 ≤ ∑ n ∈ t, w n := Finset.sum_nonneg hw
  have hpoint : ∀ n ∈ t, (∑ g, X n g) ^ 2 ≤ (q : ℝ) * ∑ g, X n g ^ 2 := by
    intro n hn
    calc
      (∑ g, X n g) ^ 2 ≤ ((hitGroups (X n)).card : ℝ) * ∑ g, X n g ^ 2 :=
        group_sum_sq_le_hits_mul_second (X n) (hX n hn)
      _ ≤ (q : ℝ) * ∑ g, X n g ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard n hn)
          (Finset.sum_nonneg (fun g _ => sq_nonneg (X n g)))
  have hsecond : (∑ n ∈ t, w n * (∑ g, X n g) ^ 2) ≤
      (q : ℝ) * groupSecondMoment t w X := by
    calc
      _ ≤ ∑ n ∈ t, w n * ((q : ℝ) * ∑ g, X n g ^ 2) :=
        Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint n hn) (hw n hn))
      _ = _ := by
        unfold groupSecondMoment
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun n hn => by ring)
  have hCS := weighted_sum_sq_le t w (fun n => ∑ g, X n g) hw
  have hle := hCS.trans (mul_le_mul_of_nonneg_left hsecond hmass)
  dsimp [groupFirstMoment] at hgap
  nlinarith

/-- Bounds for mass, first moment, and the off-diagonal contribution control the ratio. -/
theorem normalized_moment_ratio_le (G Z P Q Zup Pmin E : ℝ)
    (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hZup : Z ≤ Zup)
    (hPmin : 0 < Pmin) (hP : Pmin ≤ P) (hE : 0 ≤ E) (hQ : Q ≤ P + E) :
    G * Z * Q / P ^ 2 ≤ G * Zup / Pmin + G * Zup * E / Pmin ^ 2 := by
  have hPpos : 0 < P := hPmin.trans_le hP
  have hZuppos : 0 ≤ Zup := hZ.trans hZup
  calc
    G * Z * Q / P ^ 2 ≤ G * Z * (P + E) / P ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (mul_nonneg hG hZ))
        (sq_nonneg P)
    _ = G * Z / P + G * Z * E / P ^ 2 := by field_simp
    _ ≤ G * Zup / Pmin + G * Zup * E / Pmin ^ 2 := by
      apply add_le_add
      · exact div_le_div₀ (mul_nonneg hG hZuppos)
          (mul_le_mul_of_nonneg_left hZup hG) hPmin hP
      · exact div_le_div₀ (mul_nonneg (mul_nonneg hG hZuppos) hE)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZup hG) hE)
          (sq_pos_of_pos hPmin) (pow_le_pow_left₀ hPmin.le hP 2)


theorem compact_145_raw_positivity (Z P Q Z₀ T:ℝ)
    (hZ₀:0<Z₀) (hT:58700≤T) (hZ:0≤Z)
    (hzero:Z≤(1+1/100000:ℝ)*Z₀)
    (hfirst:(1-1/100000:ℝ)*(1-1/10000000)*T*Z₀≤P)
    (hsecond:Q≤P+(2/(10767/20000)+3/10000+1/100000:ℝ)*(1+1/10000000)*T^2*Z₀/145):
    39*Z*Q<P^2:=by
  let u:ℝ:=1/100000
  let eta:ℝ:=1/10000000
  let C:ℝ:=2/(10767/20000)+3/10000+u
  have hTpos:0<T:=by linarith
  have hlow:0<(1-u)*(1-eta)*T*Z₀:=by unfold u eta;positivity
  have hP:0<P:=hlow.trans_le hfirst
  have hE:0≤C*(1+eta)*T^2*Z₀/145:=by unfold C u eta;positivity
  have hbase:=normalized_moment_ratio_le 145 Z P Q ((1+u)*Z₀)
      ((1-u)*(1-eta)*T*Z₀) (C*(1+eta)*T^2*Z₀/145)
      (by norm_num) hZ hzero hlow hfirst hE hsecond
  have hbound:145*Z*Q/P^2≤145*(1+u)/(T*(1-u)*(1-eta))+
      C*(1+u)*(1+eta)/((1-u)^2*(1-eta)^2):=by
    refine hbase.trans_eq ?_
    unfold u eta C
    field_simp
    <;> ring
  have hcomp:145*(1+u)/(T*(1-u)*(1-eta))≤145*(1+u)/(58700*(1-u)*(1-eta)):=by
    apply div_le_div_of_nonneg_left
    · unfold u;positivity
    · unfold u eta;positivity
    · unfold u eta;gcongr
  have hmargin := compact_145_moment_margin
  change 145*(1+u)/(58700*(1-u)*(1-eta))+C*(1+u)*(1+eta)/((1-u)^2*(1-eta)^2)<145/39 at hmargin
  have hfin:145*Z*Q/P^2<145/39:=(hbound.trans (add_le_add hcomp le_rfl)).trans_lt hmargin
  have hfin':145*Z*Q<(145/39)*P^2:=(div_lt_iff₀ (sq_pos_of_pos hP)).mp hfin
  linarith only [hfin']

theorem compact_145_exists_forty_groups {α:Type*} (t:Finset α) (w:α→ℝ) (X:α→Fin 145→ℝ)
    (hw:∀ r∈t,0≤w r) (hX:∀ r∈t,∀ g,0≤X r g)
    (Z₀ T:ℝ) (hZ₀:0<Z₀) (hT:58700≤T)
    (hzero:(∑ r∈t,w r)≤(1+1/100000:ℝ)*Z₀)
    (hfirst:(1-1/100000:ℝ)*(1-1/10000000)*T*Z₀≤groupFirstMoment t w X)
    (hsecond:groupSecondMoment t w X≤groupFirstMoment t w X+
      (2/(10767/20000)+3/10000+1/100000:ℝ)*(1+1/10000000)*T^2*Z₀/145):
    ∃ r∈t,40≤(hitGroups (X r)).card:=by
  have h:=compact_145_raw_positivity (∑ r∈t,w r) (groupFirstMoment t w X)
    (groupSecondMoment t w X) Z₀ T hZ₀ hT (Finset.sum_nonneg hw) hzero hfirst hsecond
  exact exists_many_hit_groups_of_moments t w X 39 hw hX (by exact_mod_cast h)
#print axioms compact_145_raw_positivity
#print axioms compact_145_exists_forty_groups
end
end Erdos287.CompactPole
