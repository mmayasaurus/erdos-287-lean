import OmissionPoolMultiplicity
import PrimeHoleUniformDensity
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- Aggregate omission control when each actual product column
is zero-free. If the cofactor height is bounded by any fixed
power of n, a fixed multiplicity constant suffices. -/
theorem eventual_bounded_product_omission_density (R k C:ℕ) (hR:0<R) (hk:0<k) (hC:0<C):
    ∀ᶠ n:ℕ in atTop,∀ Q A:ℕ,2*n^5≤Q→Real.log (2*(Q:ℝ))≤n→0<A→
      ∀ E J H:Finset ℕ,
      (∀ q∈J,q.Prime∧n^5<q∧q≤2*n^5∧q.Coprime Q)→
      (∀ s∈E,∀ q∈J,0<s*q∧s*q<(n^5)^(k+1))→
      (∀ s∈E,∀ X⊆J.filter (fun q=>A*s*q∈H),X.Nonempty → 
         (∑ q∈X,(q:ZMod Q)⁻¹)≠0)→
      ((n:ℝ)^5)/(C*Real.log (2*(n:ℝ)^5))≤J.card→
      (R:ℝ)*(((E.product J).image (fun z=>A*z.1*z.2)∩H).card:ℝ)≤
        (((E.product J).image (fun z=>A*z.1*z.2)).card:ℝ) := by
  let D:=R*k*C
  have hD:0<D:=by dsimp [D];positivity
  filter_upwards [eventual_actual_prime_hole_density D hD,eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro Q A hQ hlog hA E J H hJ hE hz hden
  have hlocal:∀ s∈E,D*(J.filter (fun q=>A*s*q∈H)).card≤C*J.card:=by
    intro s hs
    let F:=J.filter (fun q=>A*s*q∈H)
    have hF:=hn Q hQ hlog F (fun q hq=>hJ q (Finset.mem_filter.mp hq).1) (hz s hs)
    have he:(n^5:ℝ)=((n:ℝ)^5):=by rfl
    have hlogpos:0<Real.log (2*(n:ℝ)^5):=by
      apply Real.log_pos
      have hh:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
      have hh':1≤(n:ℝ)^5:=one_le_pow₀ hh
      linarith
    have hDR:0<(D:ℝ):=by exact_mod_cast hD
    have hCR:0<(C:ℝ):=by exact_mod_cast hC
    have h1: (D:ℝ)*(F.card:ℝ)≤(n:ℝ)^5/Real.log (2*(n:ℝ)^5):=by
      apply (le_div_iff₀ hlogpos).2
      have hh: (F.card:ℝ)*((D:ℝ)*Real.log (2*(n:ℝ)^5))≤(n:ℝ)^5:=(le_div_iff₀ (mul_pos hDR hlogpos)).mp hF
      nlinarith
    have h2:(n:ℝ)^5/Real.log (2*(n:ℝ)^5)≤(C:ℝ)*(J.card:ℝ):=by
      apply (div_le_iff₀ hlogpos).2
      have hh:(n:ℝ)^5≤(J.card:ℝ)*((C:ℝ)*Real.log (2*(n:ℝ)^5)):=(div_le_iff₀ (mul_pos hCR hlogpos)).mp hden
      nlinarith
    exact_mod_cast h1.trans h2
  have hW:1<n^5:=(show 1<2^5 by decide).trans_le (Nat.pow_le_pow_left hn2 _)
  have hX:(n^5)^(k+1)-1<(n^5)^(k+1):=Nat.sub_lt (by positivity) (by decide)
  have htotal:=bounded_multiplicity_omission_rate E J H A (n^5) ((n^5)^(k+1)-1) k D C hA hW
    (fun q hq=>⟨(hJ q hq).1,(hJ q hq).2.1.le⟩) (fun s hs q hq=>⟨(hE s hs q hq).1,by have :=(hE s hs q hq).2;omega⟩) hX hlocal
  have htotalR: (D:ℝ)*(((E.product J).image (fun z=>A*z.1*z.2)∩H).card:ℝ)≤
      (C:ℝ)*k*(((E.product J).image (fun z=>A*z.1*z.2)).card:ℝ):=by exact_mod_cast htotal
  have hpos:0<(C:ℝ)*k:=by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  dsimp [D] at htotalR
  push_cast at htotalR
  change (C:ℝ)*k*(R*(((E ×ˢ J).image (fun z=>A*z.1*z.2)∩H).card:ℝ))≤((C:ℝ)*k)*(((E ×ˢ J).image (fun z=>A*z.1*z.2)).card:ℝ)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using htotalR
#print axioms eventual_bounded_product_omission_density
end Erdos287
