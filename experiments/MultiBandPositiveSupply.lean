import MultiBandSupplyCount
open scoped BigOperators
namespace Erdos287
/-- If the multiplier intervals have the expected width and
there are logarithmically many disjoint bands, the union has
positive proportional supply, despite each individual band
having only logarithmically small density. -/
theorem multiband_positive_supply (I:Finset ℕ) (E J:ℕ→Finset ℕ)
    (A L X k T:ℕ) (H C K η:ℝ)
    (hA:0<A) (hL:1<L) (hX:X<L^(k+1))
    (hH:0≤H) (hC:0<C) (hK:0<K) (hη:0≤η)
    (hJ:∀ i∈I,∀ q∈J i,q.Prime∧L≤q)
    (hE:∀ i∈I,∀ s∈E i,∀ q∈J i,0<s*q∧s*q≤X)
    (hdis: (↑I:Set ℕ).PairwiseDisjoint J)
    (hband:∀ i∈I,1 < i ∧ i ≤ T)
    (hEc:∀ i∈I,H/(K*i)≤(E i).card)
    (hJc:∀ i∈I,(i:ℝ)/(C*Real.log (2*(i:ℝ)))≤(J i).card)
    (hT:1<T) (hI:η*Real.log (2*(T:ℝ))≤I.card):
    η*H/(K*C)≤(k:ℝ)*(I.biUnion (fun i=>(E i ×ˢ J i).image (fun z=>A*z.1*z.2))).card := by
  have hlog:0<Real.log (2*(T:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*T by omega))
  have hlocal:∀ i∈I,H/(K*C*Real.log (2*(T:ℝ)))≤(E i).card*(J i).card:=by
    intro i hi
    have hi0:0<(i:ℝ):=by exact_mod_cast (show 0 < i by have :=(hband i hi).1;omega)
    have hli:0<Real.log (2*(i:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*i by have :=(hband i hi).1;omega))
    have hh:=mul_le_mul (hEc i hi) (hJc i hi) (by positivity) (by positivity)
    have he:H/(K*i)*((i:ℝ)/(C*Real.log (2*(i:ℝ))))=H/(K*C*Real.log (2*(i:ℝ))):=by field_simp
    rw [he] at hh
    refine le_trans ?_ hh
    apply div_le_div_of_nonneg_left hH (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 2 (hband i hi).2))
  have hsum:=Finset.sum_le_sum hlocal
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard:(∑ i∈I,((E i).card:ℝ)*((J i).card:ℝ))≤(k:ℝ)*(I.biUnion (fun i=>(E i ×ˢ J i).image (fun z=>A*z.1*z.2))).card:=by
    exact_mod_cast multiband_product_supply I E J A L X k hA hL hX hJ hE hdis
  refine le_trans ?_ (hsum.trans hcard)
  have hh:=mul_le_mul_of_nonneg_right hI hH
  calc
    _=η*Real.log (2*(T:ℝ))*(H/(K*C*Real.log (2*(T:ℝ)))):=by field_simp
    _≤_:=mul_le_mul_of_nonneg_right hI (by positivity)
#print axioms multiband_positive_supply
end Erdos287
