import XingNarrowArbitraryRigidity
namespace Erdos287
open scoped BigOperators
/-- Distinct exact masses supported on a common integer interval
are separated by at least the reciprocal of the product of
their denominators. For bounded-cardinality exchanges, the
exponent depends on the number of changed sites, not the
entire interval. -/
theorem xing_narrow_mass_separation (S T:Finset ℤ) (L W R:ℕ)
    (hL:0<L) (hR:0<R) (hW:1≤W)
    (hS:∀ x∈S,0≤x∧x≤(W:ℤ)) (hT:∀ x∈T,0≤x∧x≤(W:ℤ))
    (hSc:S.card≤R) (hTc:T.card≤R) (hsize:R*W^R<L)
    (hne:S≠T):
    (1:ℚ)/(L+W)^(2*R)≤|(∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x))| := by
  classical
  let U:=S∪T
  let d:=fun x:ℤ=>(L:ℤ)+x
  let P:ℤ:=∏ x∈U,d x
  have hU (x:ℤ) (hx:x∈U):0<d x∧d x≤(L:ℤ)+W:=by
    have hh:=Finset.mem_union.mp hx
    have hh':0≤x∧x≤(W:ℤ):=hh.elim (hS x) (hT x)
    dsimp [d]
    omega
  have hP:0<P:=Finset.prod_pos (fun x hx=>(hU x hx).1)
  have hPc:(0:ℚ)<P:=by exact_mod_cast hP
  have hbound:P≤((L:ℤ)+W)^(2*R):=by
    have hc:U.card≤2*R:=by
      have h:=Finset.card_union_le S T
      dsimp [U]
      omega
    calc
      _≤∏ _x∈U,((L:ℤ)+W):=Finset.prod_le_prod₀ (fun x hx=>(hU x hx).1.le) (fun x hx=>(hU x hx).2)
      _=((L:ℤ)+W)^U.card:=by simp
      _≤_:=pow_le_pow_right₀ (by omega) hc
  have hnum (A:Finset ℤ) (hA:A⊆U):
      ∃ N:ℤ,(∑ x∈A,(1:ℚ)/(L+x))=(N:ℚ)/P:=by
    let N:=∑ x∈A,P/d x
    refine ⟨N,?_⟩
    dsimp [N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    have hdx:d x∣P:=Finset.dvd_prod_of_mem d (hA hx)
    have hh:(P/d x)*d x=P:=Int.ediv_mul_cancel hdx
    have hdq:(d x:ℚ)≠0:=by exact_mod_cast (hU x (hA hx)).1.ne'
    have hhq:((P/d x:ℤ):ℚ)*(d x:ℚ)=P:=by exact_mod_cast hh
    have heq:(L:ℚ)+(x:ℚ)=(d x:ℚ):=by simp [d]
    rw [heq]
    field_simp
    linarith
  obtain ⟨a,ha⟩:=hnum S Finset.subset_union_left
  obtain ⟨b,hb⟩:=hnum T Finset.subset_union_right
  have hab:a≠b:=by
    intro he
    exact hne (xing_narrow_arbitrary_rigid S T L W R hL hR hW hS hT hSc hTc hsize (ha.trans (he ▸ hb.symm)))
  rw [ha,hb,←sub_div,abs_div,abs_of_pos hPc]
  have h1:(1:ℚ)≤|(a:ℚ)-b|:=by
    have hn:1≤|a-b|:=by
      have hne:a-b≠0:=sub_ne_zero.mpr hab
      rcases lt_or_gt_of_ne hne with h|h
      · rw [abs_of_neg h];omega
      · rw [abs_of_pos h];omega
    exact_mod_cast hn
  have hQ:(0:ℚ)<(L+W)^(2*R):=by positivity
  have hPb:(P:ℚ)≤(L+W)^(2*R):=by exact_mod_cast hbound
  calc
    _≤1/(P:ℚ):=one_div_le_one_div_of_le hPc hPb
    _≤_:=div_le_div_of_nonneg_right h1 hPc.le
#print axioms xing_narrow_mass_separation
end Erdos287
