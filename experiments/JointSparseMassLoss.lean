import JointGrowingPrimeBudget
open scoped BigOperators
namespace Erdos287

/-- A bound on the number of omitted sites yields a bound
on the exact rational difference from the full interval. -/
theorem sparse_mask_mass_loss (I A:Finset ℕ) (a B:ℕ)
    (ha:0<a) (hI:∀ n∈I,a≤n) (hA:A⊆I) (hcard:(I\A).card≤B) :
    0≤(∑ n∈I,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n) ∧
    (∑ n∈I,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)≤(B:ℚ)/a := by
  have he:∑ n∈I\A,(1:ℚ)/n=(∑ n∈I,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n):=by
    have hh:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hA
    linarith
  rw [←he]
  constructor
  · exact Finset.sum_nonneg (fun n hn=>by positivity)
  · calc
      (∑ n∈I\A,(1:ℚ)/n)≤∑ n∈I\A,(1:ℚ)/a := by
        apply Finset.sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hI n (Finset.mem_sdiff.mp hn).1)
      _=((I\A).card:ℚ)/a := by simp [div_eq_mul_inv]
      _≤(B:ℚ)/a := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
/-- A passing high-support test can be completed near the full
reciprocal mass, with an explicit bound uniform over the watched primes. -/
theorem joint_growing_prime_mass_loss (P:Finset ℕ) (a M B R:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ p≤B) (hPne:P.Nonempty)
    (hR:P.card≤R) (hB:1≤B)
    (hM:16*R*(64*B^R*R)^2*B^R≤M) :
    ∃ h:ℕ→ℕ,
      let I:=Finset.Icc a M
      let H:=highCarrierSupport I P (fun p=>p^h p)
      H.card≤R*(64*B^R*R)^2 ∧
      ((∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
         ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n) →
       ∃ A⊆I,gapSafe A a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ∧
        0≤(∑ n∈I,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n) ∧
        (∑ n∈I,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)≤
          ((R*(64*B^R*R)^2+∑ p∈P,(h p-1):ℕ):ℚ)/a) := by
  obtain ⟨h,hcard,hiff⟩:=joint_growing_prime_budget P a M B R ha hwide hP hPne hR hB hM
  refine ⟨h,hcard,?_⟩
  intro hF
  obtain ⟨A,hA,hgap,hpass,hcount⟩:=hiff.mpr hF
  exact ⟨A,hA,hgap,hpass,sparse_mask_mass_loss _ A a _ ha
    (fun n hn=>(Finset.mem_Icc.mp hn).1) hA hcount⟩

#print axioms sparse_mask_mass_loss
#print axioms joint_growing_prime_mass_loss
end Erdos287
