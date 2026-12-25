module
public import AdaptiveCarry
public import SplitDenominators
@[expose] public section
open scoped BigOperators
namespace Erdos287

def floorCount (S : List ℕ) (t : ℕ) : ℕ :=
  (S.map (fun d=>t/d)).sum
def fractionalCount (S : List ℕ) (t : ℕ) : ℚ :=
  (S.map (fun d=>((t%d:ℕ):ℚ)/(d:ℚ))).sum

/-- Exact fractional-part sum after scaling by a natural number. -/
theorem floor_fractional_count (S : List ℕ) (t : ℕ)
    (hp : ∀ d∈S,0<d) :
    (floorCount S t:ℚ)+fractionalCount S t=(t:ℚ)*unitSum S := by
  induction S with
  | nil => simp [floorCount,fractionalCount,unitSum]
  | cons d S ih =>
    have hd := hp d (by simp)
    have hdq : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
    have hs := ih (fun x hx=>hp x (by simp [hx]))
    have hdiv := Nat.mod_add_div t d
    have hcast : ((t%d:ℕ):ℚ)+(d:ℚ)*((t/d:ℕ):ℚ)=(t:ℚ) := by exact_mod_cast hdiv
    have hterm : ((t/d:ℕ):ℚ)+((t%d:ℕ):ℚ)/(d:ℚ)=(t:ℚ)*(1/(d:ℚ)) := by
      field_simp [hdq]
      linarith
    simp only [floorCount,fractionalCount,List.map_cons,List.sum_cons,Nat.cast_add,unitSum] at *
    linarith [show (t:ℚ)*(1/(d:ℚ)+unitSum S)=(t:ℚ)*(1/(d:ℚ))+(t:ℚ)*unitSum S by ring]

theorem fractional_count_nonneg (S : List ℕ) (t : ℕ) : 0≤fractionalCount S t := by
  induction S with
  | nil => simp [fractionalCount]
  | cons d S ih =>
    simp only [fractionalCount,List.map_cons,List.sum_cons] at *
    positivity

theorem fractional_count_lt_length (S : List ℕ) (t : ℕ)
    (hS : S≠[]) (hp : ∀ d∈S,0<d) :
    fractionalCount S t < (S.length:ℚ) := by
  induction S with
  | nil => contradiction
  | cons d S ih =>
    have hd := hp d (by simp)
    have hdq : 0<(d:ℚ) := by exact_mod_cast hd
    have hmod : ((t%d:ℕ):ℚ)<(d:ℚ) := by exact_mod_cast Nat.mod_lt t hd
    have hterm : ((t%d:ℕ):ℚ)/(d:ℚ)<1 := (div_lt_one hdq).mpr hmod
    cases S with
    | nil => simpa [fractionalCount] using hterm
    | cons e S =>
      have ht := ih (by simp) (fun x hx=>hp x (by simp [hx]))
      simp only [fractionalCount,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      linarith

/-- Integer deficit at every threshold, bounded by the number
of sites; no giant common denominator is needed. -/
theorem staircase_exact_deficit (S : List ℕ) (t : ℕ)
    (hS : S≠[]) (hp : ∀ d∈S,0<d) (hs : unitSum S=1) :
    floorCount S t≤t ∧ fractionalCount S t=((t-floorCount S t:ℕ):ℚ) ∧
      t-floorCount S t<S.length := by
  have h := floor_fractional_count S t hp
  rw [hs,mul_one] at h
  have hnon := fractional_count_nonneg S t
  have hle : floorCount S t≤t := by exact_mod_cast (show (floorCount S t:ℚ)≤t by linarith)
  have he : fractionalCount S t=((t-floorCount S t:ℕ):ℚ) := by rw [Nat.cast_sub hle];linarith
  exact ⟨hle,he,by exact_mod_cast (he ▸ fractional_count_lt_length S t hS hp)⟩

/-- The one-step increment is an exact divisibility indicator. -/
theorem floor_step (d t : ℕ) (hd : 0<d) :
    (t+1)/d=t/d+(if d∣t+1 then 1 else 0) := by
  have h₁ := Nat.mod_add_div t d
  have h₂ := Nat.mod_add_div (t+1) d
  have hl₁ := Nat.mod_lt t hd
  have hl₂ := Nat.mod_lt (t+1) hd
  have hle : t/d≤(t+1)/d := Nat.div_le_div_right (by omega)
  have hupper : (t+1)/d≤t/d+1 := by
    have h := Nat.add_div_le_div_add_div_add_one t 1 d
    by_cases h1 : d=1
    · subst d; simp
    · have hsmall : 1/d=0 := Nat.div_eq_of_lt (by omega)
      rw [hsmall,Nat.add_zero] at h
      exact h
  by_cases h : d∣t+1
  · rw [ite_eq_left h]
    have hm : (t+1)%d=0 := Nat.mod_eq_zero_of_dvd h
    by_contra hh
    have he : (t+1)/d=t/d := by omega
    rw [he,hm] at h₂
    omega
  · rw [ite_eq_right h,Nat.add_zero]
    have hm : (t+1)%d≠0 := fun hh=>h (Nat.dvd_of_mod_eq_zero hh)
    by_contra hh
    have he : (t+1)/d=t/d+1 := by omega
    rw [he,Nat.mul_add,Nat.mul_one] at h₂
    omega

theorem staircase_divisor_increment (S : List ℕ) (t : ℕ)
    (hp : ∀ d∈S,0<d) :
    floorCount S (t+1)=floorCount S t+(S.filter (fun d=>decide (d∣t+1))).length := by
  induction S with
  | nil => simp [floorCount]
  | cons d S ih =>
    have hd := hp d (by simp)
    have ht := ih (fun x hx=>hp x (by simp [hx]))
    simp only [floorCount,List.map_cons,List.sum_cons] at *
    rw [floor_step d t hd,ht]
    by_cases h : d∣t+1 <;> simp [h] <;> omega

#print axioms floor_fractional_count
#print axioms staircase_exact_deficit
#print axioms floor_step
#print axioms staircase_divisor_increment
end Erdos287

namespace Erdos287
open scoped BigOperators

/-- An interval of length strictly below d contains at most one
positive multiple of d. Hence its staircase increment is binary. -/
theorem short_staircase_increment (u v d : ℕ) (hd : 0<d)
    (huv : u≤v) (hspan : v-u<d) : v/d-u/d≤1 := by
  have h₁ := Nat.mod_add_div u d
  have h₂ := Nat.mod_add_div v d
  have hm₁ := Nat.mod_lt u hd
  have hm₂ := Nat.mod_lt v hd
  by_contra! H
  have hh : u/d+2≤v/d := by omega
  have hm := Nat.mul_le_mul_left d hh
  rw [Nat.mul_add] at hm
  omega

/-- The staircase increment in such an interval counts exactly
the selected denominators with a multiple in that interval. -/
theorem staircase_short_group (S : List ℕ) (u v : ℕ)
    (huv : u≤v)
    (hp : ∀ d∈S,0<d ∧ v-u<d) :
    floorCount S v-floorCount S u =
      (S.filter (fun d=>decide (u/d<v/d))).length := by
  induction S with
  | nil => simp [floorCount]
  | cons d S ih =>
    have hd := hp d (by simp)
    have ht := ih (fun x hx=>hp x (by simp [hx]))
    have hdle := Nat.div_le_div_right huv (c:=d)
    have hdelta := short_staircase_increment u v d hd.1 huv hd.2
    have hmono : floorCount S u≤floorCount S v := by
      have helper : ∀ L : List ℕ,floorCount L u≤floorCount L v := by
        intro L
        induction L with
        | nil => simp [floorCount]
        | cons a L ihL =>
          simp only [floorCount,List.map_cons,List.sum_cons] at *
          exact Nat.add_le_add (Nat.div_le_div_right huv) ihL
      exact helper S
    simp only [floorCount,List.map_cons,List.sum_cons] at *
    by_cases h : u/d<v/d <;> simp [h] <;> omega

#print axioms short_staircase_increment
#print axioms staircase_short_group
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- Quotient thresholds D/t have exactly the same small
coefficients floor(t/d), if t divides the common denominator
and d divides it. -/
theorem normalized_threshold_quotient (D t d : ℕ)
    (hD : 0<D) (ht : 0<t) (hd : 0<d)
    (htD : t∣D) (hdD : d∣D) :
    (D/d)/(D/t)=t/d := by
  have hq : 0<D/t := Nat.div_pos (Nat.le_of_dvd hD htD) ht
  have hr : 0<D/d := Nat.div_pos (Nat.le_of_dvd hD hdD) hd
  have ht' : D/t*t=D := Nat.div_mul_cancel htD
  have hd' : D/d*d=D := Nat.div_mul_cancel hdD
  apply Nat.le_antisymm
  · apply (Nat.le_div_iff_mul_le hd).mpr
    have h := Nat.div_mul_le_self (D/d) (D/t)
    have hm := Nat.mul_le_mul_right d h
    have hh : ((D/d)/(D/t)*d)*(D/t)≤t*(D/t) := by
      calc
        _ = ((D/d)/(D/t)*(D/t))*d := by ring
        _ ≤ (D/d)*d := hm
        _ = t*(D/t) := by rw [hd',Nat.mul_comm t (D/t),ht']
    exact Nat.le_of_mul_le_mul_right hh hq
  · apply (Nat.le_div_iff_mul_le hq).mpr
    have h := Nat.div_mul_le_self t d
    have hm := Nat.mul_le_mul_right (D/t) h
    have hh : (t/d*(D/t))*d≤(D/d)*d := by
      calc
        _ = (t/d*d)*(D/t) := by ring
        _ ≤ t*(D/t) := hm
        _ = (D/d)*d := by rw [Nat.mul_comm t (D/t),ht',hd']
    exact Nat.le_of_mul_le_mul_right hh hd

#print axioms normalized_threshold_quotient
end Erdos287

namespace Erdos287
/-- Below twice the minimum denominator, floor-count rows are
exact prefix counts. This can replace expensive carry coordinates
by integer count constraints. -/
theorem staircase_prefix_count (S : List ℕ) (a t : ℕ)
    (_ha : 0<a) (ht : t<2*a)
    (hS : ∀ d∈S,a≤d) :
    floorCount S t=(S.filter (fun d=>decide (d≤t))).length := by
  induction S with
  | nil => simp [floorCount]
  | cons d S ih =>
    have hd := hS d (by simp)
    have hd0 : 0<d := by omega
    have hh := ih (fun x hx=>hS x (by simp [hx]))
    have hb : t/d<2 := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
    simp only [floorCount,List.map_cons,List.sum_cons] at *
    rw [hh]
    by_cases h : d≤t
    · have hq : 1≤t/d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using h)
      have he : t/d=1 := by omega
      simp [h,he,Nat.add_comm]
    · have hz : t/d=0 := Nat.div_eq_of_lt (by omega)
      simp [h,hz]

/-- The exact deficit path changes by one minus the number of
selected denominators dividing the new threshold. This avoids
subtraction underflow by placing both counts on opposite sides. -/
theorem staircase_deficit_transport (S : List ℕ) (t : ℕ)
    (hne : S≠[]) (hp : ∀ d∈S,0<d) (hs : unitSum S=1) :
    (t+1-floorCount S (t+1))+(S.filter (fun d=>decide (d∣t+1))).length =
       (t-floorCount S t)+1 := by
  have h1 := (staircase_exact_deficit S t hne hp hs).1
  have h2 := (staircase_exact_deficit S (t+1) hne hp hs).1
  have h3 := staircase_divisor_increment S t hp
  omega
#print axioms staircase_prefix_count
#print axioms staircase_deficit_transport
end Erdos287
