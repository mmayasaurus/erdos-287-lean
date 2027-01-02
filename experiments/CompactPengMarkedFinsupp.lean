import CompactPengMarkedCoeffBound
import CompactPengDivisorTupleCount
import CompactPengSmallJointPayment
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The actual marked coefficients may be made finitely supported,
positive-coordinate coefficients, with no change on admissible tuples. -/
def compactCappedCoeff {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (W y:ℕ) (A:Finset (Fin k→Fin k)) (d:Fin k→ℕ):ℝ :=
    if (∀ i,0<d i) ∧ (∀ i,(d i).Coprime W) ∧ (∀ p:ℕ,p.Prime→p∣d (e (.inl 1))→p≤y) then
      compactMarkedRealCoefficient e u a h N A d else 0

theorem compact_capped_coeff_finite {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (W y:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0):
    (Function.support (compactCappedCoeff e u a h N W y A)).Finite:=by
  apply (compact_marked_real_finite e u a h N A ha ha' hh hcap hN he).subset
  intro d hd
  change compactCappedCoeff e u a h N W y A d≠0 at hd
  unfold compactCappedCoeff at hd
  split_ifs at hd
  · exact hd
  · exact False.elim (hd rfl)

def compactCappedFinsupp {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (W y:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0):
    (Fin k→ℕ)→₀ℝ:=
  Finsupp.ofSupportFinite _ (compact_capped_coeff_finite e u a h N W y A ha ha' hh hcap hN he)

theorem compact_capped_coeff_admissible {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (W y:ℕ) (A:Finset (Fin k→Fin k))
    (d:(Fin k→ℕ)×(Fin k→ℕ)) (hd:compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) d):
    compactCappedCoeff e u a h N W y A d.1=compactMarkedRealCoefficient e u a h N A d.1 ∧
    compactCappedCoeff e u a h N W y A d.2=compactMarkedRealCoefficient e u a h N A d.2:=by
  constructor
  · unfold compactCappedCoeff
    rw [if_pos ⟨fun i=>Nat.pos_of_ne_zero (hd.1.1 i).1.ne_zero,fun i=>(hd.1.2.1 i).1,fun p hp h=>hd.2.2 p hp (Or.inl h)⟩]
  · unfold compactCappedCoeff
    rw [if_pos ⟨fun i=>Nat.pos_of_ne_zero (hd.1.1 i).2.ne_zero,fun i=>(hd.1.2.1 i).2,fun p hp h=>hd.2.2 p hp (Or.inr h)⟩]

theorem compact_capped_finsupp_mass (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W y:ℕ)
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u)
    (hδ:δ+2*a≤1/1000) :
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    (∑ d∈lam.support,|lam d|)≤N^(1/1000:ℝ)*(1+Real.log N)^(n+1) :=by
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  have hsupport(d:Fin (n+2)→ℕ)(hd:d∈lam.support):
      (∀ i,0<d i) ∧ compactMarkedRealCoefficient (compactJointOrder n) u a h N (compactJointAdmissible n h δ) d≠0 ∧
        lam d=compactMarkedRealCoefficient (compactJointOrder n) u a h N (compactJointAdmissible n h δ) d:=by
    have hz:=Finsupp.mem_support_iff.mp hd
    change compactCappedCoeff (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) d≠0 at hz
    unfold compactCappedCoeff at hz
    split_ifs at hz with H
    · exact ⟨H.1,hz,by change compactCappedCoeff _ _ _ _ _ _ _ _ d=_;unfold compactCappedCoeff;rw [if_pos H]⟩
    · exact False.elim (hz rfl)
  have hbox:lam.support⊆compactProductBox (Fin (n+2)) ⌊N^(1/1000:ℝ)⌋₊:=by
    intro d hd
    obtain ⟨hp,hn,_⟩:=hsupport d hd
    apply compact_mem_product_box.mpr
    exact ⟨Nat.le_floor ((compact_marked_product_support n u a h δ N ha hh hcap hN hs he d hp hn).trans (Real.rpow_le_rpow_of_exponent_le hN.le hδ)),fun i=>(hp i).ne'⟩
  have hcoeff:∀ d∈lam.support,|lam d|≤1:=by
    intro d hd
    obtain ⟨hp,_,heq⟩:=hsupport d hd
    rw [heq]
    exact compact_marked_coefficient_abs_le_one n u a h δ N ha hh hcap hN hu h0 h1 hs he hc d hp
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
#print axioms compact_capped_coeff_admissible
#print axioms compact_capped_finsupp_mass
end
end Erdos287.CompactPole
