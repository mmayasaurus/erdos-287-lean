import DeficientMatchingMass
open scoped BigOperators
namespace Erdos287

/-- Without equal cardinalities, unmatched sites each cost at most
    1/a in absolute mass. Adjacent matched pairs cost only O(a^-2). -/
theorem partial_matching_absolute_bound (R A C:Finset ℕ) (f:ℕ→ℕ)
    (a:ℕ) (ha:0<a)
    (hR:∀ n∈R,a≤n) (hA:∀ n∈A,a≤n)
    (hC:C⊆R) (himg:C.image f⊆A) (hinj:Set.InjOn f (↑C:Set ℕ))
    (hadj:∀ n∈C,adjacentSites n (f n)) :
    |(∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)|≤
      (C.card:ℚ)/((a:ℚ)*(a+1))+
        ((R\C).card+(A\C.image f).card:ℕ)/(a:ℚ) := by
  classical
  let U := R\C
  let V := A\C.image f
  have hL := Finset.sum_sdiff (f:=fun n : ℕ=>(1:ℚ)/n) hC
  have hR' := Finset.sum_sdiff (f:=fun n : ℕ=>(1:ℚ)/n) himg
  have hmatch := matched_mass_change_bound C (C.image f) f a ha
    (fun n hn=>hR n (hC hn)) (fun n hn=>hA n (himg hn)) rfl hinj hadj
  have hb (S:Finset ℕ) (hs:∀ n∈S,a≤n) :
      (∑ n∈S,(1:ℚ)/n)≤(S.card:ℚ)/a := by
    calc _ ≤ ∑ _n∈S,1/(a:ℚ) := Finset.sum_le_sum (by
           intro n hn
           have ha' : (0:ℚ)<a := by exact_mod_cast ha
           have hn' : (0:ℚ)<n := by exact_mod_cast ha.trans_le (hs n hn)
           exact (div_le_div_iff_of_pos_left (by norm_num) hn' ha').2 (by exact_mod_cast hs n hn))
         _ = _ := by simp [div_eq_mul_inv]
  have hu := hb U (fun n hn=>hR n (Finset.mem_sdiff.mp hn).1)
  have hv := hb V (fun n hn=>hA n (Finset.mem_sdiff.mp hn).1)
  have hu0 : 0≤∑ n∈U,(1:ℚ)/n := Finset.sum_nonneg (fun _ _=>by positivity)
  have hv0 : 0≤∑ n∈V,(1:ℚ)/n := Finset.sum_nonneg (fun _ _=>by positivity)
  change (∑ n∈U,(1:ℚ)/n)+(∑ n∈C,(1:ℚ)/n)=∑ n∈R,(1:ℚ)/n at hL
  change (∑ n∈V,(1:ℚ)/n)+(∑ n∈C.image f,(1:ℚ)/n)=∑ n∈A,(1:ℚ)/n at hR'
  change |(∑ n∈A,(1:ℚ)/n)-(∑ n∈R,(1:ℚ)/n)|≤
      (C.card:ℚ)/((a:ℚ)*(a+1))+((U.card+V.card:ℕ):ℚ)/a
  rw [abs_le] at hmatch ⊢
  push_cast
  rw [add_div]
  constructor <;> linarith [hmatch.1,hmatch.2]

#print axioms partial_matching_absolute_bound
end Erdos287
