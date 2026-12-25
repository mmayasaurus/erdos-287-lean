module
public import TriadicCarryFixture
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic
public import ResidueExperiment
@[expose] public section
open scoped BigOperators
namespace Erdos287

def ternaryLcm : List ℕ → ℕ
  | [] => 1
  | d::xs => Nat.lcm d (ternaryLcm xs)

theorem ternaryLcm_pos (xs : List ℕ) (hp : ∀ d∈xs, 0<d) : 0<ternaryLcm xs := by
  induction xs with
  | nil => decide
  | cons d xs ih =>
    have hd := hp d (by simp)
    have ht := ih (fun t ht => hp t (by simp [ht]))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' ht.ne')

theorem ternaryLcm_dvd (xs : List ℕ) (d : ℕ) (hd : d∈xs) : d∣ternaryLcm xs := by
  induction xs with
  | nil => simp at hd
  | cons a xs ih =>
    simp only [List.mem_cons] at hd
    cases hd with
    | inl h => subst a; exact Nat.dvd_lcm_left _ _
    | inr h => exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem ternaryLcm_factorization_bound (xs : List ℕ) (k : ℕ)
    (hp : ∀ d∈xs,0<d) (hb : ∀ d∈xs,d.factorization 3≤k) :
    (ternaryLcm xs).factorization 3≤k := by
  induction xs with
  | nil => simp [ternaryLcm]
  | cons d xs ih =>
    have hd := hp d (by simp)
    have ht := ternaryLcm_pos xs (fun t ht => hp t (by simp [ht]))
    have he := ih (fun t ht => hp t (by simp [ht])) (fun t ht => hb t (by simp [ht]))
    have hh := hb d (by simp)
    simp only [ternaryLcm,Nat.factorization_lcm hd.ne' ht.ne',Finsupp.sup_apply]
    exact max_le hh he

/-- A canonical clearing factor exists with the exact 3-adic exponent
and coprime residual multiplier, no extra assumptions on xs. -/
theorem canonical_ternary_clear (xs : List ℕ) (t : ℕ)
    (hp : ∀ d∈xs, 0<d) (hb : ∀ d∈xs, d≤6*3^t) :
    ∃ L U : ℕ, 0<L ∧ L=60*3^t*U ∧ Nat.Coprime 9 U ∧
      (∀ d∈xs,d∣L) ∧
      (∀ d∈xs, ¬3^t∣d → 9∣L/d) := by
  let B := 60*3^t
  let L := Nat.lcm B (ternaryLcm xs)
  have hB : 0<B := by dsimp [B]; positivity
  have hT := ternaryLcm_pos xs hp
  have hL : 0<L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hB.ne' hT.ne')
  have hbd (d : ℕ) (hd : d∈xs) : d.factorization 3 ≤ t+1 := by
    by_contra! H
    have H' : t+2≤d.factorization 3 := by omega
    have hdiv := (Nat.prime_three.pow_dvd_iff_le_factorization (hp d hd).ne').mpr H'
    have hle := Nat.le_of_dvd (hp d hd) hdiv
    have hcap := hb d hd
    rw [pow_add] at hle
    have hpow : 0<3^t := by positivity
    norm_num at hle
    omega
  have hBval : B.factorization 3=t+1 := by
    dsimp [B]
    rw [Nat.factorization_mul (by decide : 60≠0) (by positivity)]
    rw [Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_three]
    have h60 : (60:ℕ).factorization 3=1 := by
      have h1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 60≠0) (k:=1)).mp (by decide)
      have h2 : ¬2≤(60:ℕ).factorization 3 := by
        intro hh
        have := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 60≠0) (k:=2)).mpr hh
        norm_num at this
      omega
    rw [h60]
    omega
  have hLval : L.factorization 3=t+1 := by
    dsimp [L]
    rw [Nat.factorization_lcm hB.ne' hT.ne',Finsupp.sup_apply,hBval]
    exact max_eq_left (ternaryLcm_factorization_bound xs (t+1) hp hbd)
  have hdiv : B∣L := Nat.dvd_lcm_left _ _
  obtain ⟨U,hU⟩ := hdiv
  have hUpos : 0<U := by
    by_contra! hh
    have : U=0 := by omega
    rw [hU,this,Nat.mul_zero] at hL
    omega
  have hUval : U.factorization 3=0 := by
    rw [hU,Nat.factorization_mul hB.ne' hUpos.ne',Finsupp.add_apply,hBval] at hLval
    omega
  have hU3 : Nat.Coprime 3 U := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hUpos.ne' (k:=1)).mp (by simpa using h)
    omega
  have hU9 : Nat.Coprime 9 U := by simpa using hU3.pow_left 2
  have hdL (d : ℕ) (hd : d∈xs) : d∣L :=
    dvd_trans (ternaryLcm_dvd xs d hd) (Nat.dvd_lcm_right _ _)
  refine ⟨L,U,hL, hU,hU9, hdL,?_⟩
  intro d hd hn
  have hlt : d.factorization 3<t := by
    by_contra! hno
    exact hn ((Nat.prime_three.pow_dvd_iff_le_factorization (hp d hd).ne').mpr hno)
  have hquot : L/d>0 := Nat.div_pos (Nat.le_of_dvd hL (hdL d hd)) (hp d hd)
  have hval : (L/d).factorization 3 = L.factorization 3-d.factorization 3 := by
    rw [Nat.factorization_div (hdL d hd)]
    rfl
  have htwo : 2≤(L/d).factorization 3 := by omega
  simpa using (Nat.prime_three.pow_dvd_iff_le_factorization hquot.ne' (k:=2)).mpr htwo

/-- Sum over the six possible carrier locations, with indicators
on the original denominator list. -/
theorem six_carrier_sum (S : Finset ℕ) (h U L : ℕ) (hh : 0<h)
    (hL : L=60*h*U) (hb : ∀ d∈S,d≤6*h) (hp : ∀ d∈S,0<d) :
    ∑ d ∈ S.filter (fun d => h∣d), L/d =
      U*(60*(if h∈S then 1 else 0)+30*(if 2*h∈S then 1 else 0)+
      20*(if 3*h∈S then 1 else 0)+15*(if 4*h∈S then 1 else 0)+
      12*(if 5*h∈S then 1 else 0)+10*(if 6*h∈S then 1 else 0)) := by
  classical
  let T := (Finset.Icc 1 6).filter (fun c => c*h ∈ S)
  have ht : T.image (fun c => c*h) = S.filter (fun d => h∣d) := by
    ext d
    change d ∈ T.image (fun c => c*h) ↔ d ∈ S.filter (fun d => h∣d)
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨(Finset.mem_filter.mp hc).2,by exact Nat.dvd_mul_left _ _⟩
    · rintro ⟨hdS,hd⟩
      obtain ⟨c,hc⟩ := hd
      have hcpos := hp d hdS
      have hcb := hb d hdS
      rw [hc] at hcpos hcb
      have hcl : 1≤c := by
        by_contra! h0
        have : c=0 := by omega
        simp [this] at hcpos
      have hcu : c≤6 := by
        by_contra! hbad
        have hh' := Nat.mul_lt_mul_of_pos_left hbad hh
        omega
      refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcl,hcu⟩,?_⟩,?_⟩
      · simpa [hc,Nat.mul_comm] using hdS
      · simp [hc,Nat.mul_comm]
  rw [← ht,Finset.sum_image]
  · have hsum : ∑ c ∈ T, L/(c*h) = ∑ c∈T,U*(60/c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hL,six_carrier_weight h U c hh (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1)]
    rw [hsum,← Finset.mul_sum]
    congr 1
    simp only [T,Finset.sum_filter]
    norm_num [show Finset.Icc 1 6 = ({1,2,3,4,5,6}:Finset ℕ) by decide,Finset.sum_insert]
    try simp only [mul_ite,mul_one,mul_zero]
    try ring
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_right hh hab

/-- Fully canonical modulo-nine constraint on the original distinct
denominator list with maximum 6*3^t, t≥1. -/
theorem canonical_ternary_mask (xs : List ℕ) (t : ℕ)
    (ht : 1≤t) (hn : xs.Nodup) (hp : ∀ d∈xs,0<d)
    (hb : ∀ d∈xs,d≤6*3^t) (hm : 6*3^t∈xs)
    (he : numer xs=denom xs) :
    let h := 3^t
    let a := if h∈xs then (1:ℕ) else 0
    let b := if 2*h∈xs then (1:ℕ) else 0
    let c := if 3*h∈xs then (1:ℕ) else 0
    let d := if 4*h∈xs then (1:ℕ) else 0
    let e := if 5*h∈xs then (1:ℕ) else 0
    c=1 ∧
    ((a=1 ∧ b=0 ∧ d=0 ∧ e=0) ∨
     (a=0 ∧ b=0 ∧ d=1 ∧ e=0) ∨
     (a=1 ∧ b=1 ∧ d=1 ∧ e=0) ∨
     (a=0 ∧ b=1 ∧ d=0 ∧ e=1) ∨
     (a=1 ∧ b=0 ∧ d=1 ∧ e=1)) := by
  classical
  dsimp
  obtain ⟨L,U,hL,hLU,hU,hd,hR⟩ := canonical_ternary_clear xs t hp hb
  let S := xs.toFinset
  let h := 3^t
  let R := ∑ d∈S.filter (fun d => ¬h∣d), L/d
  have hh : 0<h := by dsimp [h]; positivity
  have hpart := six_carrier_sum S h U L hh hLU
    (fun d hd => hb d (List.mem_toFinset.mp hd))
    (fun d hd => hp d (List.mem_toFinset.mp hd))
  have hsum : ∑ d∈S, L/d = L := by
    rw [show (∑ d∈S,L/d)=(xs.map (fun d => L/d)).sum from List.sum_toFinset _ hn]
    exact sum_div_eq_of_cleared L xs hp hd he
  have hr : 9∣R := by
    apply Finset.dvd_sum
    intro d hd
    exact hR d (List.mem_toFinset.mp (Finset.mem_filter.mp hd).1) (Finset.mem_filter.mp hd).2
  have h9 : 9∣L := by
    rw [hLU]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    rw [pow_succ]
    refine ⟨20*3^n*U,?_⟩
    ring
  have hsplit : (∑ d∈S.filter (fun d => h∣d),L/d)+R=L := by
    dsimp [R]
    rw [Finset.sum_filter_add_sum_filter_not S (fun d => h∣d)]
    exact hsum
  rw [hpart] at hsplit
  have hF : 6*h∈S := List.mem_toFinset.mpr hm
  simp only [hF,if_true] at hsplit
  have hh' := triadic_six_transfer
    (if h∈S then 1 else 0) (if 2*h∈S then 1 else 0)
    (if 3*h∈S then 1 else 0) (if 4*h∈S then 1 else 0)
    (if 5*h∈S then 1 else 0) 1 U R L
    (by split <;> omega) (by split <;> omega) (by split <;> omega)
    (by split <;> omega) (by split <;> omega) rfl hU hr h9 hsplit
  simpa [S,h] using hh'

/-- Concrete anchor transfer: M=6*3^t forces 3*3^t to occur;
if the two smallest carriers are absent then the fourth must occur
and the fifth is absent. -/
theorem canonical_ternary_forced (xs : List ℕ) (t : ℕ)
    (ht : 1≤t) (hn : xs.Nodup) (hp : ∀ d∈xs,0<d)
    (hb : ∀ d∈xs,d≤6*3^t) (hm : 6*3^t∈xs)
    (he : numer xs=denom xs) :
    3*3^t∈xs ∧
      (3^t∉xs → 2*3^t∉xs → (4*3^t∈xs ∧ 5*3^t∉xs)) := by
  have hh := canonical_ternary_mask xs t ht hn hp hb hm he
  dsimp at hh
  constructor
  · by_contra h
    simp [h] at hh
  · intro h1 h2
    simp [h1,h2] at hh
    simpa using hh.2
theorem canonical_ternary_high_start (xs : List ℕ) (t : ℕ)
    (ht : 1≤t) (hn : xs.Nodup) (hp : ∀ d∈xs,0<d)
    (hb : ∀ d∈xs,d≤6*3^t) (hm : 6*3^t∈xs)
    (he : numer xs=denom xs) (hlo : ∀ d∈xs,2*3^t<d) :
    3*3^t∈xs ∧ 4*3^t∈xs ∧ 5*3^t∉xs := by
  have hh := canonical_ternary_forced xs t ht hn hp hb hm he
  refine ⟨hh.1,hh.2 ?_ ?_⟩
  · intro hd
    have := hlo _ hd
    have hp : 0<3^t := by positivity
    omega
  · intro hd
    have := hlo _ hd
    omega
#print axioms canonical_ternary_high_start
#print axioms canonical_ternary_forced
#print axioms canonical_ternary_mask
#print axioms six_carrier_sum
#print axioms canonical_ternary_clear
end Erdos287
