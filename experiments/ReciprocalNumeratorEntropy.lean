import ReciprocalEntropyLargePrime
import HighExceptionContact
open scoped BigOperators
namespace Erdos287

/-- Cleared positive numerators are counted without treating duplicate
    sums as independent choices. -/
noncomputable def numeratorValues (U : Finset ℕ) (D : ℕ) : Finset ℕ :=
  U.powerset.image (fun S=>∑ n∈S,D/n)

theorem numerator_values_card (U : Finset ℕ) (D : ℕ)
    (hD : 0<D) (hd : ∀ n∈U,0<n ∧ n∣D) :
    (numeratorValues U D).card =
    (subsetValues U (fun n=>(1:ℚ)/n)).card := by
  classical
  let f : ℕ → ℚ := fun j=>(j:ℚ)/D
  have he : (numeratorValues U D).image f =
      subsetValues U (fun n=>(1:ℚ)/n) := by
    ext x
    simp only [numeratorValues,subsetValues,Finset.mem_image]
    have eqn (S : Finset ℕ) (hS : S⊆U) :
        f (∑ n∈S,D/n)=∑ n∈S,(1:ℚ)/n := by
      dsimp [f]
      rw [Nat.cast_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnpos,hnd⟩ := hd n (hS hn)
      apply (div_eq_div_iff (by exact_mod_cast hD.ne' : (D:ℚ)≠0) (by exact_mod_cast hnpos.ne' : (n:ℚ)≠0)).2
      have hq : ((D/n:ℕ):ℚ)*(n:ℚ)=D := by exact_mod_cast Nat.div_mul_cancel hnd
      simpa using hq
    constructor
    · rintro ⟨j,⟨S,hS,rfl⟩,rfl⟩
      exact ⟨S,hS,(eqn S (Finset.mem_powerset.mp hS)).symm⟩
    · rintro ⟨S,hS,rfl⟩
      exact ⟨∑ n∈S,D/n,⟨S,hS,rfl⟩,eqn S (Finset.mem_powerset.mp hS)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hD' : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
    change (x:ℚ)/D=(y:ℚ)/D at hxy
    have h := (div_left_inj₀ hD').mp hxy
    exact_mod_cast h
  rw [←he,Finset.card_image_of_injective _ hf]

theorem numerator_entropy_exception_bound
    (K D D₀ B L C : ℕ) (P V Q : Finset ℕ)
    (hD : 0<D) (hD₀ : 0<D₀)
    (hd : ∀ n∈Finset.Icc 1 K,0<n ∧ n∣D)
    (hd₀ : ∀ n∈Finset.Icc 1 K∩V,0<n ∧ n∣D₀)
    (hB : ∑ n∈Finset.Icc 1 K∩V,D₀/n≤B)
    (hP : ∀ p∈P,0<p)
    (hcover : ∀ n∈Finset.Icc 1 K\V,∃ p∈P,p∣n)
    (hQ : ∀ p∈Q,p.Prime ∧ L≤p)
    (hsize : ∑ n∈Finset.Icc 1 K,D/n<L^(C+1)) :
    (possibleBadPrimes Q (numeratorValues (Finset.Icc 1 K) D)).card ≤
      ((B+1)*2^(∑ p∈P,K/p))*C := by
  have hN : ∀ n∈numeratorValues (Finset.Icc 1 K) D,0<n→n<L^(C+1) := by
    intro n hn _
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hn
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)) hsize
  have he := distinct_numerator_exception_budget Q _ L C hQ hN
  have hc := reciprocal_entropy_large_prime K D₀ B P V hD₀ hP hd₀ hB hcover
  have hcard : (numeratorValues (Finset.Icc 1 K) D).card≤(B+1)*2^(∑ p∈P,K/p) := by
    rw [numerator_values_card _ D hD hd]
    exact hc
  exact he.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hcard))

#print axioms numerator_values_card
#print axioms numerator_entropy_exception_bound
end Erdos287
