import CompactPengFiniteCoeffSupport
import CompactPengZeroCoefficientBound
import CompactPengMarkedFinsupp
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
local instance (p:Prop):Decidable p:=Classical.propDecidable p
set_option maxHeartbeats 1000000

def compactZeroCoeff (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ) (d:Fin (n+2)→ℕ):ℝ:=
  if (∀ i,0<d i)∧(∀ i,(d i).Coprime W) then compactJointRealCoefficient n u h δ N d else 0

theorem compact_zero_coeff_finite (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0):
    (Function.support (compactZeroCoeff n u h δ N W)).Finite:=by
  apply (compact_joint_coefficient_support_finite n u h δ N hh hcap hN he).subset
  intro d hd
  change compactZeroCoeff n u h δ N W d≠0 at hd
  unfold compactZeroCoeff at hd
  split_ifs at hd
  · exact hd
  · exact False.elim (hd rfl)

def compactZeroFinsupp (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0):(Fin (n+2)→ℕ)→₀ℝ:=
  Finsupp.ofSupportFinite _ (compact_zero_coeff_finite n u h δ N W hh hcap hN he)

theorem compact_zero_finsupp_shape (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d:Fin (n+2)→ℕ) (hd:d∈(compactZeroFinsupp n u h δ N W hh hcap hN he).support):
    (∀ i,0<d i)∧(∀ i,(d i).Coprime W)∧(∀ i,Squarefree (d i))∧
      compactJointRealCoefficient n u h δ N d≠0 ∧
      compactZeroFinsupp n u h δ N W hh hcap hN he d=compactJointRealCoefficient n u h δ N d:=by
  have hz:=Finsupp.mem_support_iff.mp hd
  change compactZeroCoeff n u h δ N W d≠0 at hz
  unfold compactZeroCoeff at hz
  split_ifs at hz with H
  · refine ⟨H.1,H.2,?_,hz,?_⟩
    · intro i
      by_contra hbad
      apply hz
      unfold compactJointRealCoefficient
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hbad]
      simp
    · change compactZeroCoeff _ _ _ _ _ _ _=_
      unfold compactZeroCoeff
      rw [if_pos H]
  · exact False.elim (hz rfl)
theorem compact_zero_finsupp_mass (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u) (hδ:δ≤1/1000):
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    (∑ d∈lam.support,|lam d|)≤N^(1/1000:ℝ)*(1+Real.log N)^(n+1):=by
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  have hbox:lam.support⊆compactProductBox (Fin (n+2)) ⌊N^(1/1000:ℝ)⌋₊:=by
    intro d hd
    obtain ⟨hp,_,_,hn,_⟩:=compact_zero_finsupp_shape n u h δ N W hh hcap hN he d hd
    apply compact_mem_product_box.mpr
    exact ⟨Nat.le_floor ((compact_zero_product_support n u h δ N hh hcap hN hs he d hp hn).trans (Real.rpow_le_rpow_of_exponent_le hN.le hδ)),fun i=>(hp i).ne'⟩
  have hcoeff:∀ d∈lam.support,|lam d|≤1:=by
    intro d hd
    obtain ⟨hp,_,_,_,heq⟩:=compact_zero_finsupp_shape n u h δ N W hh hcap hN he d hd
    rw [heq]
    exact compact_zero_coefficient_abs_le_one n u h δ N hh hcap hN hu h0 h1 hs he hc d hp
  have hmass:=compact_finsupp_tuple_l1_bound_pos (by omega:n+2>0) ⌊N^(1/1000:ℝ)⌋₊ lam hbox hcoeff
  have hf:(⌊N^(1/1000:ℝ)⌋₊:ℝ)≤N^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have hfo:1≤⌊N^(1/1000:ℝ)⌋₊:=Nat.le_floor (by simpa using Real.one_le_rpow hN.le (by norm_num:0≤(1/1000:ℝ)))
  have hlog:Real.log ⌊N^(1/1000:ℝ)⌋₊≤Real.log N:=by
    have h:=Real.log_le_log (by exact_mod_cast (show 0<⌊N^(1/1000:ℝ)⌋₊ by omega)) hf
    rw [Real.log_rpow (by linarith:0<N)] at h
    exact h.trans (by nlinarith [Real.log_nonneg hN.le])
  apply hmass.trans
  rw [show n+2-1=n+1 by omega]
  gcongr
#print axioms compact_zero_finsupp_shape
#print axioms compact_zero_finsupp_mass
end
end Erdos287.CompactPole
