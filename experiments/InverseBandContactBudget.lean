import EntropyInverseGrowthLog
import BandContactReduction
open scoped BigOperators
namespace Erdos287
/-- Fully finite inverse-threshold transfer: take an entropy threshold
X and Q=inverseEntropy X. Its overshoot is a factor two. No
regular-variation theorem or asymptotic error is needed to apply the
uniform band contact reduction to an actual counterexample. -/
theorem inverse_band_contacts_exclude :
    ∃ δ:ℝ,0<δ ∧ δ<1 ∧ ∃ N:ℕ,∀ X L B a M:ℕ,∀ ys:List ℕ,
    ∀ P C:Finset ℕ,∀ f g:ℕ→ℕ,
      let Q:=inverseEntropy X
      1<X →
      Counterexample (a::ys) →
      (a::ys).getLast (by simp)=M →
      (∀ p∈P,p.Prime ∧ L≤p ∧ p≤M ∧ M<p*p ∧ M/p≤Q) →
      (∀ i∈C,f i∈P ∧ f i∣i) →
      (∀ i∈C,g i∈P ∧ g i∣i+1) →
      (∀ p∈P,(C.filter (fun i=>f i=p)).card≤Q) →
      (∀ p∈P,(C.filter (fun i=>g i=p)).card≤Q) →
      (∀ i∈C,a ≤ i ∧ i+1≤M) →
      Q*Nat.lcmUpto Q<L^(B+1) →
      2*(B:ℝ)*((N:ℝ)*2^N+(Q:ℝ)*(2*(X:ℝ))^(1-δ))*(Q:ℝ)<(C.card:ℝ) →
      False := by
  obtain ⟨δ,hδ,hδ1,N,hN⟩:=strict_band_uniform_exception_one_height (1/16) (by norm_num)
  refine ⟨δ,hδ,hδ1,N,?_⟩
  intro X L B a M ys P C f g Q hX hc hM hP hleft hright hF hG hI hsize hcount
  have hh:=hN Q L B (1/16) (by rfl) P (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1⟩) hsize
  have hXmax:entropyCount Q<2*X:=(inverse_entropy_overshoot X hX).2
  have hR:(entropyCount Q:ℝ)≤2*(X:ℝ):=by exact_mod_cast hXmax.le
  have hpow:=Real.rpow_le_rpow (by positivity : 0≤(entropyCount Q:ℝ)) hR (by linarith : 0≤1-δ)
  let Bad:=(Finset.Icc 1 Q).biUnion (fun H=>possibleBadPrimes P
      (numeratorValues (strictBand (1/16) H) (Nat.lcmUpto H)))
  have hbad:(Bad.card:ℝ)≤(B:ℝ)*((N:ℝ)*2^N+(Q:ℝ)*(2*(X:ℝ))^(1-δ)):=by
    change (Bad.card:ℝ)≤(B:ℝ)*((N:ℝ)*2^N+(Q:ℝ)*(entropyCount Q:ℝ)^(1-δ)) at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (le_rfl : (N:ℝ)*2^N≤(N:ℝ)*2^N) (mul_le_mul_of_nonneg_left hpow (by positivity : 0≤(Q:ℝ)))) (by positivity))
  have hcard:(2:ℝ)*(Bad.card:ℝ)*(Q:ℝ)<C.card:=by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad (by norm_num:0≤(2:ℝ))) (by positivity : 0≤(Q:ℝ))
    exact hh.trans_lt (by simpa [mul_assoc] using hcount)
  have hcardN:2*Bad.card*Q<C.card:=by exact_mod_cast hcard
  exact band_entropy_contacts_exclude a M Q ys P C f g hc hM
    (fun p hp=>⟨(hP p hp).1,(hP p hp).2.2⟩) hleft hright hF hG hI hcardN

#print axioms inverse_band_contacts_exclude
end Erdos287
