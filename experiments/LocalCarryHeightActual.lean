module
public import LocalCarryHeight
public import SplitDenominators
public import CoverLCM
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace Erdos287

theorem local_scaled_weight (d X r : ℕ)
    (hd : 0<d) (hdiv : d∣X) :
    (X*r)/d = r*(X/d) := by
  have hh : d∣X*r := dvd_mul_of_dvd_left hdiv _
  apply Nat.eq_of_mul_eq_mul_right hd
  rw [Nat.div_mul_cancel hh, Nat.mul_assoc, Nat.div_mul_cancel hdiv, Nat.mul_comm]

/-- The height budget follows from an original rational sum-one
list with the upper layers grouped first. X clears the high
denominators; the lower denominators' weights at X*r are divisible
by p^(H+h). X may be the LCM of the upper denominators alone. -/
theorem local_carry_height_actual (T L : List ℕ) (a X p H h r : ℕ)
    (hT : T.Nodup) (hNE : T ≠ [])
    (hX : 0<X)
    (hpT : ∀ d∈T,0<d ∧ a≤d ∧ d∣X)
    (hpL : ∀ d∈L,0<d ∧ d∣X*r ∧ p^(H+h)∣(X*r)/d)
    (hc : (p^(H+h)).Coprime r)
    (hs : unitSum (T++L)=1)
    (hq : p^(H+h)∣X) :
    a*p^(H+h)≤T.length*X := by
  classical
  let D := X*r
  have hp : ∀ d∈T++L,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with ht|hl
    · exact (hpT d ht).1
    · exact (hpL d hl).1
  have hdiv : ∀ d∈T++L,d∣D := by
    intro d hd
    rcases List.mem_append.mp hd with ht|hl
    · exact dvd_mul_of_dvd_left (hpT d ht).2.2 _
    · exact (hpL d hl).2.1
  have hclear := sum_div_eq_of_cleared D (T++L) hp hdiv ((unitSum_one_iff _ hp).mp hs)
  simp only [List.map_append,List.sum_append] at hclear
  have hupper : (T.map (fun d=>D/d)).sum = r*(T.map (fun d=>X/d)).sum := by
    have helper : ∀ V : List ℕ, (∀ d∈V,0<d ∧ d∣X) →
        (V.map (fun d=>D/d)).sum = r*(V.map (fun d=>X/d)).sum := by
      intro V
      induction V with
      | nil => simp
      | cons d V ih =>
        intro hh
        have hd := hh d (by simp)
        simp only [List.map_cons,List.sum_cons]
        rw [local_scaled_weight d X r hd.1 hd.2,ih (fun x hx=>hh x (by simp [hx])),Nat.mul_add]
    exact helper T (fun d hd=>⟨(hpT d hd).1,(hpT d hd).2.2⟩)
  rw [hupper] at hclear
  have hlower : p^(H+h)∣(L.map (fun d=>D/d)).sum := by
    have helper : ∀ V : List ℕ, (∀ d∈V,p^(H+h)∣D/d) →
        p^(H+h)∣(V.map (fun d=>D/d)).sum := by
      intro V
      induction V with
      | nil => simp
      | cons d V ih =>
        intro hh
        simp only [List.map_cons,List.sum_cons]
        exact Nat.dvd_add (hh d (by simp)) (ih (fun x hx=>hh x (by simp [hx])))
    exact helper L (fun d hd=>(hpL d hd).2.2)
  obtain ⟨R,hR⟩ := hlower
  have hDdiv : p^(H+h)∣D := dvd_mul_of_dvd_left hq _
  obtain ⟨B,hB⟩ := hDdiv
  rw [hR,hB] at hclear
  have hsum : (∑ d∈T.toFinset,X/d)=(T.map (fun d=>X/d)).sum := by
    rw [List.sum_toFinset _ hT]
  have hpos : 0 < ∑ d∈T.toFinset,X/d := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil T hNE
    have hd' : d∈T.toFinset := by simpa using hd
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd hX (hpT d hd).2.2) (hpT d hd).1)
      (Finset.single_le_sum (fun _ _=>Nat.zero_le _) hd')
  have hh := local_carry_height T.toFinset id (fun d=>X/d) a X p H h r R B
    (fun d hd => (hpT d (by simpa using hd)).2.1)
    (fun d hd => Nat.mul_div_cancel' (hpT d (by simpa using hd)).2.2)
    hpos hc (by rw [hsum]; exact hclear)
  simpa [List.toFinset_card_of_nodup hT] using hh
#print axioms local_carry_height_actual
end Erdos287

namespace Erdos287

/-- Canonical choice of the global clearing denominator: if X
is the upper-layer cover with exact valuation E, and every
lower site has valuation at most E-k, the coprime multiplier
and divisibility hypotheses are automatic. -/
theorem local_carry_height_canonical (T L : List ℕ) (a X p E k : ℕ)
    (hp : p.Prime) (hk : k≤E)
    (hT : T.Nodup) (hNE : T≠[]) (hX : 0<X)
    (hpT : ∀ d∈T,0<d ∧ a≤d ∧ d∣X)
    (hpL : ∀ d∈L,0<d ∧ d.factorization p≤E-k)
    (hval : X.factorization p=E) (hs : unitSum (T++L)=1) :
    a*p^k≤T.length*X := by
  let Y := listLCM L
  have hY : 0<Y := listLCM_pos L (fun d hd=>(hpL d hd).1)
  have helper : ∀ V : List ℕ,
      (∀ d∈V,0<d ∧ d.factorization p≤E-k) →
      (listLCM V).factorization p≤E := by
    intro V
    induction V with
    | nil => simp [listLCM]
    | cons d V ih =>
      intro hh
      have hd := hh d (by simp)
      have hV := listLCM_pos V (fun x hx=>(hh x (by simp [hx])).1)
      have ht := ih (fun x hx=>hh x (by simp [hx]))
      change (d.lcm (listLCM V)).factorization p≤E
      rw [Nat.factorization_lcm hd.1.ne' hV.ne',Finsupp.sup_apply]
      exact max_le (hd.2.trans (Nat.sub_le _ _)) ht
  have hYval : Y.factorization p≤E := helper L hpL
  let D := X.lcm Y
  have hD : 0<D := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hX.ne' hY.ne')
  have hDval : D.factorization p=E := by
    dsimp [D]
    rw [Nat.factorization_lcm hX.ne' hY.ne',Finsupp.sup_apply,hval]
    exact max_eq_left hYval
  obtain ⟨r,hr⟩ := Nat.dvd_lcm_left X Y
  change D=X*r at hr
  have hrpos : 0<r := by
    by_contra! H
    have : r=0 := by omega
    rw [hr,this,Nat.mul_zero] at hD
    omega
  have hrval : r.factorization p=0 := by
    rw [hr,Nat.factorization_mul hX.ne' hrpos.ne',add_apply,hval] at hDval
    omega
  have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr (fun h => by
    have hh := (hp.pow_dvd_iff_le_factorization hrpos.ne' (k:=1)).mp (by simpa using h)
    omega)
  have hpow : p^k∣X := (hp.pow_dvd_iff_le_factorization hX.ne').mpr (by omega)
  have hpL' : ∀ d∈L, 0<d ∧ d∣X*r ∧ p^(k+0)∣(X*r)/d := by
    intro d hd
    have hd0 := (hpL d hd).1
    have hdD : d∣D := dvd_trans (dvd_listLCM L d hd) (Nat.dvd_lcm_right X Y)
    have hquot : 0<D/d := Nat.div_pos (Nat.le_of_dvd hD hdD) hd0
    have hv : (D/d).factorization p=E-d.factorization p := by
      rw [Nat.factorization_div hdD]
      change D.factorization p-d.factorization p=_
      rw [hDval]
    have hlow := (hpL d hd).2
    have hdiv := (hp.pow_dvd_iff_le_factorization hquot.ne' (k:=k)).mpr (by omega)
    exact ⟨hd0,hr ▸ hdD,by simpa [←hr] using hdiv⟩
  simpa using local_carry_height_actual T L a X p k 0 r hT hNE hX hpT hpL'
    (hcop.pow_left (k+0)) hs (by simpa using hpow)
#print axioms local_carry_height_canonical
end Erdos287
