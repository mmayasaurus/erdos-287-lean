import TopCarrierEndpointCount
import JointLogarithmicPrimeRate
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- At a scale band, all exceptional pairs fit into two thin
strips indexed by the finite exceptional endpoint pool. -/
def badEndpointPairs (E:Finset ℕ) (X:ℕ):Finset (ℕ×ℕ) :=
  ((Finset.Icc 1 X).product (Finset.Icc 1 X)).filter (fun z=>z.1∈E ∨ z.2∈E)

theorem bad_endpoint_pair_count (E:Finset ℕ) (X:ℕ) :
    (badEndpointPairs E X).card≤2*X*E.card := by
  classical
  have hsub:badEndpointPairs E X⊆
      (E.product (Finset.Icc 1 X))∪((Finset.Icc 1 X).product E):=by
    intro z hz
    obtain ⟨hprod,he⟩:=Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hprod
    exact Finset.mem_union.mpr (he.elim (fun h=>Or.inl (Finset.mem_product.mpr ⟨h,h2⟩))
      (fun h=>Or.inr (Finset.mem_product.mpr ⟨h1,h⟩)))
  apply (Finset.card_le_card hsub).trans
  apply (Finset.card_union_le _ _).trans
  simp [Finset.card_product]
  ring_nf
  omega

theorem band_exception_count (P:Finset ℕ) (r X:ℕ) (hP:P.card=r) :
    (badEndpointPairs (highPowerProductPool P (4*(r^2+2*r+1)) (4*(r+1))) X).card
      ≤2*X*r*(4*(r+1))*(4*(r^2+2*r+1)) := by
  apply (bad_endpoint_pair_count _ _).trans
  have h:=high_power_product_pool_card P (4*(r^2+2*r+1)) (4*(r+1))
  rw [hP] at h
  calc
    _≤2*X*(r*(4*(r+1))*(4*(r^2+2*r+1))):=Nat.mul_le_mul_left _ h
    _=_:=by ring

theorem eventually_band_exception_count (c:ℝ) (hc:0<c) :
    ∀ᶠ r:ℕ in atTop,∀ P:Finset ℕ,P.card=r→∀ X:ℕ,2^(4*r)≤X→
      ((badEndpointPairs (highPowerProductPool P (4*(r^2+2*r+1)) (4*(r+1))) X).card:ℝ)
        < c*(X:ℝ)^2 := by
  have hp:Tendsto (fun r:ℕ=>(2:ℝ)^r) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_poly_le_pow_two 4 256,eventually_ge_atTop (1:ℕ),
    hp.eventually_gt_atTop (1/c+1)] with r hpoly hr hc'
  intro P hP X hX
  have hcount:=band_exception_count P r X hP
  have hsmall:2*r*(4*(r+1))*(4*(r^2+2*r+1))≤256*r^4:=by
    have h1:r+1≤2*r:=by omega
    have h2:r^2+2*r+1≤4*r^2:=by nlinarith [Nat.mul_le_mul_left r hr]
    calc
      _≤2*r*(4*(2*r))*(4*(4*r^2)):=by gcongr
      _=_:=by ring
  have htotal:2*r*(4*(r+1))*(4*(r^2+2*r+1))≤2^r:=hsmall.trans hpoly
  have hcount':(badEndpointPairs (highPowerProductPool P (4*(r^2+2*r+1)) (4*(r+1))) X).card≤X*2^r:=by
    calc
      _≤X*(2*r*(4*(r+1))*(4*(r^2+2*r+1))):=hcount.trans_eq (by ring)
      _≤_:=Nat.mul_le_mul_left X htotal
  have hX4:(2:ℝ)^(4*r)≤X:=by exact_mod_cast hX
  have hXpow: (2:ℝ)^(4*r)=((2:ℝ)^r)^4:=by rw [Nat.mul_comm,pow_mul]
  rw [hXpow] at hX4
  have hY:1<(2:ℝ)^r:=by nlinarith [show 0<1/c by positivity]
  have hcY:1<c*(2:ℝ)^r:=by
    have h:1/c<(2:ℝ)^r:=by linarith
    exact (div_lt_iff₀ hc).mp h |>.trans_eq (by ring)
  have hcY4:(2:ℝ)^r<c*((2:ℝ)^r)^4:=by
    have h1:=mul_lt_mul_of_pos_right hcY (show 0<((2:ℝ)^r)^3 by positivity)
    have h2:(2:ℝ)^r≤((2:ℝ)^r)^3:=by
      simpa using pow_le_pow_right₀ hY.le (show 1≤3 by decide)
    nlinarith
  have hXpos:0<(X:ℝ):=lt_of_lt_of_le (by positivity) hX4
  have hlt:(2:ℝ)^r<c*(X:ℝ):=hcY4.trans_le (mul_le_mul_of_nonneg_left hX4 hc.le)
  have hcast:((badEndpointPairs (highPowerProductPool P (4*(r^2+2*r+1)) (4*(r+1))) X).card:ℝ)≤(X:ℝ)*2^r:=by exact_mod_cast hcount'
  exact hcast.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hlt hXpos])
#print axioms bad_endpoint_pair_count
#print axioms band_exception_count
#print axioms eventually_band_exception_count
end Erdos287
