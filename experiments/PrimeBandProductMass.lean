import PrimeDyadicReciprocalMass
import ParityCofactorSupply
open Filter
open scoped BigOperators
namespace Erdos287
noncomputable section
def reciprocalProductMass (P : Finset (Finset ℕ)) : ℝ :=
  ∑ A∈P, (1:ℝ)/(∏ q∈A,(q:ℝ))

/-- One new prime is added from a band disjoint from every
previously chosen subset. The reciprocal mass multiplies exactly. -/
theorem reciprocalProductMass_extend (P:Finset (Finset ℕ)) (Q:Finset ℕ)
    (hd:∀ A∈P,Disjoint A Q) :
    reciprocalProductMass (P.biUnion (fun A=>Q.image (fun q=>insert q A))) =
      reciprocalProductMass P * (∑ q∈Q,(1:ℝ)/q) := by
  classical
  unfold reciprocalProductMass
  rw [Finset.sum_biUnion]
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A hA
    have hnot:∀ q∈Q,q∉A:=fun q hq hqa=>Finset.disjoint_left.mp (hd A hA) hqa hq
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.prod_insert (hnot q hq)]
      rw [one_div_mul_one_div,mul_comm]
    · intro q hq r hr he
      change insert q A=insert r A at he
      have hmem:q∈insert r A:=he ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hmem).resolve_right (hnot q hq)
  · intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro C hCA hCB
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hCA
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hCB
    have hqnot:q∉B:=fun h=>Finset.disjoint_left.mp (hd B hB) h hq
    have hqmem:q∈insert r B:=he.symm ▸ Finset.mem_insert_self _ _
    have hqr:q=r:=(Finset.mem_insert.mp hqmem).resolve_right hqnot
    subst r
    have hqA:q∉A:=fun h=>Finset.disjoint_left.mp (hd A hA) h hq
    have hin:=congrArg (fun S:Finset ℕ=>S.erase q) he
    rw [Finset.erase_insert hqnot,Finset.erase_insert hqA] at hin
    exact hne hin.symm

#print axioms reciprocalProductMass_extend

/-- A quantitative bound for floor losses: if an interval is
at least eight product spacings wide, at least half the
ideal one-in-four cofactor count survives rounding. -/
theorem reciprocal_cofactor_floor (W d:ℕ) (hd:0<d) (hW:8*d≤W) :
    (W:ℝ)/(8*(d:ℝ)) ≤ (((W/d)/4:ℕ):ℝ) := by
  have h8:8≤W/d:=(Nat.le_div_iff_mul_le hd).2 hW
  have hdiv:W/d/4*4+(W/d)%4=W/d:=by rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  have hmod:(W/d)%4<4:=Nat.mod_lt _ (by decide)
  have hq:W/d+1≤8*(W/d/4):=by omega
  have hW':W<(W/d+1)*d:=by
    have h:=Nat.div_add_mod W d
    rw [Nat.mul_comm d] at h
    nlinarith [Nat.mod_lt W hd]
  have hh:W≤8*(W/d/4)*d:=le_trans hW'.le (Nat.mul_le_mul_right _ hq)
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast (show W≤W/d/4*(8*d) by nlinarith)
#print axioms reciprocal_cofactor_floor
end
end Erdos287

namespace Erdos287
/-- The reciprocal mass of a chosen product family converts
to a rigorous count of actual smooth multipliers, with no
rounding assumptions beyond each product being small enough. -/
theorem parity_smooth_supply_from_mass (U V Y L k ε p:ℕ)
    (hU:0<U) (hUV:U≤V) (hL:2≤L) (hK:V<L^(k+1))
    (hp:p.Prime) (hp2:p≠2) (hε:ε<2)
    (P:Finset (Finset ℕ))
    (hP:∀ A∈P,∀ q∈A,q.Prime∧L≤q∧q≤Y∧q≠p∧q≠2)
    (hprod:∀ A∈P,0<∏ q∈A,q)
    (hcof:∀ A∈P,V/(∏ q∈A,q)≤Y)
    (hW:∀ A∈P,8*(∏ q∈A,q)≤V-U) :
    (((V-U:ℕ):ℝ)/8)*reciprocalProductMass P≤
      (2:ℝ)^k*((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ) := by
  classical
  have hh:=parity_smooth_product_interval_supply U V Y L k ε p hU hUV hL hK hp hp2 hε P hP hprod hcof
    (fun A hA=>cofactor_ceil_positive U _ hU (hprod A hA))
    (fun A hA m hlo hhi=>cofactor_ceil_floor_geometry U V _ m (hprod A hA) hlo hhi)
  have hc:((∑ A∈P,((V-U)/(∏ q∈A,q))/4:ℕ):ℝ)≤
      (2:ℝ)^k*((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ):=by exact_mod_cast hh
  refine le_trans ?_ hc
  rw [Nat.cast_sum,reciprocalProductMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  have hb:=reciprocal_cofactor_floor (V-U) (∏ q∈A,q) (hprod A hA) (hW A hA)
  push_cast at hb
  convert hb using 1
  ring

#print axioms parity_smooth_supply_from_mass
end Erdos287
