import ActualContactFibers
import ContactProductFactorization
open scoped BigOperators
namespace Erdos287

/-- An all-scale weighted shifted-divisor hypothesis directly rules out
    the original list. Prime label divisibility gives the multiplicity
    bounds automatically; individual weights log(p)log(q) are bounded
    by log(M)^2. -/
theorem log_weight_contacts_exclude_list
    (xs : List ℕ) (M K A D₀ B L E : ℕ) (P V Q C : Finset ℕ)
    (f g : ℕ→ℕ)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (hhi : ∀ d∈xs,d≤M) (he : numer xs=denom xs)
    (hM : 1≤M) (hA : 0<A) (hD₀ : 0<D₀)
    (hd : ∀ n∈Finset.Icc 1 K,0<n ∧ n∣A)
    (hd₀ : ∀ n∈Finset.Icc 1 K∩V,0<n ∧ n∣D₀)
    (hB : ∑ n∈Finset.Icc 1 K∩V,D₀/n≤B)
    (hP : ∀ p∈P,0<p)
    (hcover : ∀ n∈Finset.Icc 1 K\V,∃ p∈P,p∣n)
    (hQ : ∀ p∈Q,p.Prime ∧ L≤p ∧ M<p*(K+1))
    (hsize : ∑ n∈Finset.Icc 1 K,A/n<L^(E+1))
    (hleft : ∀ i∈C,f i∈Q ∧ f i∣i)
    (hright : ∀ i∈C,g i∈Q ∧ g i∣i+1)
    (hC : ∀ i : ℕ, i ∈ C → 0 < i ∧ i + 1 ≤ M)
    (hc : ((2*(((B+1)*2^(∑ p∈P,K/p))*E*K):ℕ):ℝ)*
      (Real.log M)^2 < ∑ i∈C,Real.log (f i)*Real.log (g i))
    (hinterval : ∀ i : ℕ, i ∈ C → (∃ a : ℕ, a ∈ xs ∧ a ≤ i) ∧ (∃ b : ℕ, b ∈ xs ∧ i + 1 ≤ b)) :
    False := by
  apply weighted_contacts_exclude_list xs M K A D₀ B L E P V Q C f g
    (fun i=>Real.log (f i)*Real.log (g i)) ((Real.log M)^2)
    hg hpos hhi he hA hD₀ hd hd₀ hB hP hcover hQ hsize hleft hright
  · intro p hp
    exact left_contact_fiber_bound C f M K p (hQ _ hp).1.pos (hQ _ hp).2.2
      (fun n hn=>⟨(hC n hn).1,by have h:=(hC n hn).2;omega⟩) (fun n hn=>(hleft n hn).2)
  · intro p hp
    exact right_contact_fiber_bound C g M K p (hQ _ hp).1.pos (hQ _ hp).2.2
      (fun n hn=>(hC n hn).2) (fun n hn=>(hright n hn).2)
  · positivity
  · intro i hi
    obtain ⟨hfQ,hfd⟩ := hleft i hi
    obtain ⟨hgQ,hgd⟩ := hright i hi
    have hf := (hQ _ hfQ).1
    have hg' := (hQ _ hgQ).1
    have hfl : f i≤M := (Nat.le_of_dvd (hC i hi).1 hfd).trans (by have h:=(hC i hi).2;omega)
    have hgl : g i≤M := (Nat.le_of_dvd (Nat.succ_pos i) hgd).trans (hC i hi).2
    have hl1 : Real.log (f i)≤Real.log M := Real.strictMonoOn_log.monotoneOn
      (by change (0:ℝ)<(f i:ℝ); exact_mod_cast hf.pos) (by change (0:ℝ)<(M:ℝ); exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hfl)
    have hl2 : Real.log (g i)≤Real.log M := Real.strictMonoOn_log.monotoneOn
      (by change (0:ℝ)<(g i:ℝ); exact_mod_cast hg'.pos) (by change (0:ℝ)<(M:ℝ); exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hgl)
    have hposg : 0≤Real.log (g i) := Real.log_nonneg (by exact_mod_cast hg'.one_lt.le)
    have hposM : 0≤Real.log M := Real.log_nonneg (by exact_mod_cast hM)
    rw [pow_two]
    exact mul_le_mul hl1 hl2 hposg hposM
  · exact hc
  · exact hinterval

#print axioms log_weight_contacts_exclude_list
end Erdos287
