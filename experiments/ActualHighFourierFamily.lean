import ActualHighHeightSum
import ActualTallFourierFamilies
open scoped BigOperators
namespace Erdos287
/-- No assumed height-sum estimate is needed for pairwise
    coprime moduli above sqrt(M) and rows of inverse cofactors. -/
theorem actual_high_fourier_family (rows:Finset ℕ) (M k L R:ℕ)
    (J:ℕ→Finset ℕ) (E Q X:ℝ)
    (hk:0<k) (hR:(k+1)^(k*2^k)*L≤R^k)
    (hE:0≤E) (hQ:0≤Q)
    (h0:2*E*Q≤X) (h1:28*(R:ℝ)*Q≤X) (h2:128*(R:ℝ)^2*E*Q^3≤X)
    (hp:∀ p∈rows,0<p) (hh:∀ p∈rows,M<p*p)
    (hc:∀ p∈rows,∀ q∈rows,p≠q→p.Coprime q)
    (hL:∀ p∈rows,(M/p+2)*p≤L)
    (hlog:∀ p∈rows,Real.log (2*(p:ℝ))≤E)
    (hX:∀ p∈rows,X≤((M/p:ℕ):ℝ))
    (hJ:∀ p∈rows,∀ j∈J p,0<j ∧ j≤M/p ∧ j.Coprime p)
    (hzero:∀ p∈rows,∀ S⊆J p,S.Nonempty→(∑ j∈S,(j:ZMod p)⁻¹)≠0) :
    Q*(∑ p∈rows,((J p).card:ℝ))≤M := by
  apply actual_tall_fourier_family rows id (fun p=>M/p) J k L R E Q X M
    hk hR hE hQ h0 h1 h2 hp _ hL hlog hX hJ hzero
  · exact_mod_cast actual_high_height_sum rows M hp hh hc
  · intro p hpr
    change M/p≤p
    apply (Nat.div_le_iff_le_mul (hp p hpr)).2
    have h := hh p hpr
    have h' : M≤p*p := h.le
    omega

#print axioms actual_high_fourier_family
end Erdos287
