import CompactPengActualCoeffData
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000

theorem compact_factor_bounded (N:ℝ) (d:ℕ) (s:ℝ) :
    ‖oneDivisorFactor N d s‖=‖(ArithmeticFunction.moebius d:ℂ)‖*Real.exp (-(Real.log d/Real.log N)) :=by
  rw [oneDivisorFactor,norm_mul,mellinExponential_norm]

/-- The actual jointly marked arithmetic coefficient is equal to its
real physical expression for every allowed divisor tuple. -/
theorem compact_concrete_marked_inverse (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ)
    (m:ℕ) (C R:ℝ) (ha:0<a) (ha':a≤1/2) (hh:0<h)
    (hcap:(n+2:ℝ)*h≤1) (hm:3≤m) (hC:0≤C) (hR:0≤R)
    (hu:ContDiff ℝ m u) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD:∀ j≤(2:ℕ),∀ x:ℝ,|iteratedDeriv j u x|≤R^j)
    (hFourier:∀ (j:Fin (n+2)) w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤C)
    (d:Fin (n+2)→ℕ) (hd:d (compactJointOrder n (.inl 0))=1) :
    compactMarkedCoeff (compactJointOrder n) N (compactJointCellDensity n u h) (compactJointAdmissible n h δ) (compactSmallMellin u a) d=
      (compactMarkedRealCoefficient (compactJointOrder n) u a h N (compactJointAdmissible n h δ) d:ℂ) :=by
  classical
  let e:=compactJointOrder n
  let A:=compactJointAdmissible n h δ
  let f:=compactJointCellDensity n u h
  let P:Fin (n+2)→Fin (n+2)→ℝ→ℂ:=fun _ j t=>((kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have hR' (i j:Fin (n+2)) (b:ℕ):
      (∫ s,f i j s*oneDivisorFactor N b s)=(ArithmeticFunction.moebius b:ℂ)*P i j (Real.log b/Real.log N) :=
    compact_safe_cell_coeff_data u h (compactCellA j) (compactCellC j) 1 N m C hh hu he
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').2 hm hC (hFourier j) b
  have hM (i j:Fin (n+2)):Integrable (f i j):=
    (compact_safe_cell_data u h (compactCellA j) (compactCellC j) 1 m C hh hu hs he
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').1
      (compact_cell_shifts_endpoint (n+2) h hh j hcap').2 hm hC (hFourier j)).2.1
  have hP (i j:Fin (n+2)):(∫ s,f i j s)=P i j 0:=by
    simpa [oneDivisorFactor,mellinExponential] using hR' i j 1
  have hi (i j:Fin (n+2)):Integrable (fun s=>f i j s*if i=e (.inl 0)∨i=e (.inl 1) then 1 else oneDivisorFactor N (d i) s):=by
    by_cases h:i=e (.inl 0)∨i=e (.inl 1)
    · simpa [h] using hM i j
    · simp only [if_neg h]
      apply Integrable.mono' ((hM i j).norm.const_mul (‖(ArithmeticFunction.moebius (d i):ℂ)‖*Real.exp (-(Real.log (d i)/Real.log N))))
      · exact (hM i j).aestronglyMeasurable.mul (by unfold oneDivisorFactor mellinExponential; exact (by fun_prop : Continuous (fun s:ℝ=>(ArithmeticFunction.moebius (d i):ℂ)*Complex.exp (-((1+(s:ℂ)*Complex.I)*(Real.log (d i)/Real.log N:ℝ))))).aestronglyMeasurable)
      · exact Eventually.of_forall fun s=>by rw [norm_mul,compact_factor_bounded]; simp [mul_comm]
  have hQ:=compact_small_mellin_coeff_of_cutoff u a R N ha ha' hR (hu.of_le (by exact_mod_cast (show 2≤m by omega))) hD he (d (e (.inl 1)))
  rw [compact_marked_exact_inverse e N f P A (compactSmallMellin u a) (fun t=>(compactSmallProfile u a t:ℝ)) d hd hi hP (fun i j=>hR' i j (d i)) hQ]
  unfold compactMarkedRealCoefficient
  rw [if_pos hd]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h:i=Fin.natAdd n (0:Fin 2)∨i=Fin.natAdd n (1:Fin 2) <;> simp [h,e,P]
#print axioms compact_factor_bounded
#print axioms compact_concrete_marked_inverse
end
end Erdos287.CompactPole
