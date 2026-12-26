import ActualEntropyContact
open scoped BigOperators
namespace Erdos287

/-- If every contact weight is bounded by W, exceeding the weighted
    exceptional budget forces the unweighted cardinality inequality.
    This allows analytic estimates on shifted weighted divisor sums. -/
theorem weighted_contact_count {V : Type*} [DecidableEq V]
    (C : Finset V) (w : V→ℝ) (W : ℝ) (E : ℕ)
    (hW : 0≤W) (hw : ∀ i∈C,w i≤W)
    (hc : (E:ℝ)*W<∑ i∈C,w i) : E<C.card := by
  have hsum : (∑ i∈C,w i)≤(C.card:ℝ)*W := by
    calc
      _ ≤ ∑ _i∈C,W := Finset.sum_le_sum hw
      _ = _ := by simp
  by_contra! h
  have hh : (C.card:ℝ)≤E := by exact_mod_cast h
  have hmul := mul_le_mul_of_nonneg_right hh hW
  linarith

/-- General exact two-factor expansion of the weighted contact signal.
    With x=log(n), y=log(n+1), and a,b the small-prime log factors,
    this reduces the analytic question to a shifted divisor correlation. -/
theorem contact_correlation_expansion {V : Type*} [DecidableEq V]
    (C : Finset V) (x y a b : V→ℝ) :
    (∑ i∈C,(x i-a i)*(y i-b i)) =
      (∑ i∈C,x i*y i) - (∑ i∈C,a i*y i) -
      (∑ i∈C,x i*b i) + (∑ i∈C,a i*b i) := by
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

/-- A weight estimate on actual adjacency candidates transfers to
    the exact arithmetic certificate with no probabilistic assumption. -/
theorem weighted_contacts_exclude_list
    (xs : List ℕ) (M K A D₀ B L E : ℕ) (P V Q C : Finset ℕ)
    (f g : ℕ→ℕ) (w : ℕ→ℝ) (W : ℝ)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (hhi : ∀ d∈xs,d≤M) (he : numer xs=denom xs)
    (hA : 0<A) (hD₀ : 0<D₀)
    (hd : ∀ n∈Finset.Icc 1 K,0<n ∧ n∣A)
    (hd₀ : ∀ n∈Finset.Icc 1 K∩V,0<n ∧ n∣D₀)
    (hB : ∑ n∈Finset.Icc 1 K∩V,D₀/n≤B)
    (hP : ∀ p∈P,0<p)
    (hcover : ∀ n∈Finset.Icc 1 K\V,∃ p∈P,p∣n)
    (hQ : ∀ p∈Q,p.Prime ∧ L≤p ∧ M<p*(K+1))
    (hsize : ∑ n∈Finset.Icc 1 K,A/n<L^(E+1))
    (hleft : ∀ i∈C,f i∈Q ∧ f i∣i)
    (hright : ∀ i∈C,g i∈Q ∧ g i∣i+1)
    (hF : ∀ p∈Q,(C.filter (fun i=>f i=p)).card≤K)
    (hG : ∀ p∈Q,(C.filter (fun i=>g i=p)).card≤K)
    (hW : 0≤W) (hw : ∀ i∈C,w i≤W)
    (hc : ((2*(((B+1)*2^(∑ p∈P,K/p))*E*K):ℕ):ℝ)*W<∑ i∈C,w i)
    (hinterval : ∀ i : ℕ, i ∈ C → (∃ a : ℕ, a ∈ xs ∧ a ≤ i) ∧ (∃ b : ℕ, b ∈ xs ∧ i + 1 ≤ b)) :
    False := by
  have hc' := weighted_contact_count C w W (2*(((B+1)*2^(∑ p∈P,K/p))*E*K)) hW hw hc
  exact entropy_contacts_exclude_list xs M K A D₀ B L E P V Q C f g hg hpos hhi he
    hA hD₀ hd hd₀ hB hP hcover hQ hsize hleft hright hF hG hc' hinterval

#print axioms weighted_contact_count
#print axioms contact_correlation_expansion
#print axioms weighted_contacts_exclude_list
end Erdos287
