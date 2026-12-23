module
public import SuffixMoment
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Sum of approximations separates the next integer moment exactly. -/
theorem sum_approx_succ (M : ℚ) (xs : List Nat) (n : Nat) :
    (xs.map (fun x : Nat=>recipApprox M (x:ℚ) (n+1))).sum =
    (xs.map (fun x : Nat=>recipApprox M (x:ℚ) n)).sum +
      ((xs.map (fun x : Nat=>(x^(n+1):Nat))).sum:ℚ)/M^(n+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow]
    rw [ih]
    rw [recipApprox]
    rw [add_div]
    ring

/-- Short suffixes with equal reciprocal sums and identical approximation
    through order n must share their next integer moment if the error
    width is <1; no assumption on the denominators being prime. -/
theorem equal_suffix_next_moment (M D : ℚ) (xs ys : List Nat) (n : Nat)
    (hM : 0<M) (hD : D<M) (hD0 : 0≤D)
    (hx : ∀ x∈xs,(x:ℚ)≤D) (hy : ∀ y∈ys,(y:ℚ)≤D)
    (hmass : (xs.map (fun x : Nat=>1/(M-(x:ℚ)))).sum =
      (ys.map (fun y : Nat=>1/(M-(y:ℚ)))).sum)
    (hprev : (xs.map (fun x : Nat=>recipApprox M (x:ℚ) n)).sum =
      (ys.map (fun y : Nat=>recipApprox M (y:ℚ) n)).sum)
    (hwidth : (max xs.length ys.length:ℚ)*D^(n+2)<M-D) :
    (xs.map (fun x : Nat=>x^(n+1))).sum=(ys.map (fun y : Nat=>y^(n+1))).sum := by
  let E := (max xs.length ys.length:ℚ)*(D^(n+2)/(M^(n+2)*(M-D)))
  let R := (xs.map (fun x : Nat=>1/(M-(x:ℚ)))).sum -
      (xs.map (fun x : Nat=>recipApprox M (x:ℚ) n)).sum
  have hpow : 0<M^(n+2) := pow_pos hM _
  have hMD : 0<M-D := sub_pos.mpr hD
  have hE : E*M^(n+2)<1 := by
    change ((max xs.length ys.length:ℚ)*(D^(n+2)/(M^(n+2)*(M-D))))*M^(n+2)<1
    have he : ((max xs.length ys.length:ℚ)*(D^(n+2)/(M^(n+2)*(M-D))))*M^(n+2)=
        ((max xs.length ys.length:ℚ)*D^(n+2))/(M-D) := by
      field_simp
    rw [he]
    exact (div_lt_one hMD).2 hwidth
  have ax := list_sum_remainder M D (xs.map (fun x : Nat=>(x:ℚ))) hM hD (by
    intro x hx'
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx'
    exact ⟨Nat.cast_nonneg k,hx k hk⟩) (n+1)
  have ay := list_sum_remainder M D (ys.map (fun x : Nat=>(x:ℚ))) hM hD (by
    intro x hx'
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx'
    exact ⟨Nat.cast_nonneg k,hy k hk⟩) (n+1)
  simp only [List.map_map,Function.comp_def,List.length_map] at ax ay
  rw [sum_approx_succ M xs n] at ax
  rw [sum_approx_succ M ys n] at ay
  have hcoef : 0≤D^(n+2)/(M^(n+2)*(M-D)) := div_nonneg (pow_nonneg hD0 _) (mul_nonneg hpow.le hMD.le)
  have hxle : (xs.length:ℚ)≤(max xs.length ys.length:ℚ) := by exact_mod_cast le_max_left _ _
  have hyle : (ys.length:ℚ)≤(max xs.length ys.length:ℚ) := by exact_mod_cast le_max_right _ _
  have ux : 0≤R-((xs.map (fun x : Nat=>(x^(n+1):Nat))).sum:ℚ)/M^(n+2) ∧
      R-((xs.map (fun x : Nat=>(x^(n+1):Nat))).sum:ℚ)/M^(n+2)≤E := by
    dsimp [R,E]
    constructor
    · linarith [ax.1]
    · linarith [ax.2,mul_le_mul_of_nonneg_right hxle hcoef]
  have uy : 0≤R-((ys.map (fun x : Nat=>(x^(n+1):Nat))).sum:ℚ)/M^(n+2) ∧
      R-((ys.map (fun x : Nat=>(x^(n+1):Nat))).sum:ℚ)/M^(n+2)≤E := by
    dsimp [R,E]
    rw [hmass,hprev]
    constructor
    · linarith [ay.1]
    · linarith [ay.2,mul_le_mul_of_nonneg_right hyle hcoef]
  have h := suffix_moment_unique M E R (n+1)
      ((xs.map (fun x : Nat=>x^(n+1))).sum:ℤ) ((ys.map (fun x : Nat=>x^(n+1))).sum:ℤ)
      hM hE (by simpa only [Int.cast_natCast] using ux) (by simpa only [Int.cast_natCast] using uy)
  exact_mod_cast h

#print axioms equal_suffix_next_moment
end Erdos287
