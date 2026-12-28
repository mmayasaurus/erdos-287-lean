import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
open scoped BigOperators ArithmeticFunction.Moebius
namespace Erdos287

/-- Möbius inversion over complementary divisors gives upper-divisor
coordinates for the diagonalized Selberg quadratic form. -/
theorem upper_divisor_coordinates (P:ℕ) (hP:0<P) (Y:ℕ→ℝ) :
    ∃ F:ℕ→ℝ, ∀ l, l∣P →
      (∑ d∈P.divisors,if l∣d then F d else 0)=Y l := by
  classical
  let g:ℕ→ℝ:=fun n=>Y (P/n)
  let f:ℕ→ℝ:=fun n=>∑ x∈n.divisorsAntidiagonal,(μ x.1:ℝ)*g x.2
  have hf:∀ n>0,∑ i∈n.divisors,f i=g n:=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _=>rfl)
  refine ⟨fun d=>f (P/d),?_⟩
  intro l hl
  have hl0:0<l:=Nat.pos_of_dvd_of_pos hl hP
  have hpl:P/l∣P:=Nat.div_dvd_of_dvd hl
  have hpl0:0<P/l:=Nat.div_pos (Nat.le_of_dvd hP hl) hl0
  calc
    _ = ∑ d∈P.divisors,if l∣P/d then f (P/(P/d)) else 0 := by
      exact (Nat.sum_div_divisors P (fun d=>if l∣d then f (P/d) else 0)).symm
    _ = ∑ d∈P.divisors,if d∣P/l then f d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP:=Nat.dvd_of_mem_divisors hd
      rw [Nat.div_div_self hdP hP.ne']
      have he:(l∣P/d)↔d∣P/l:=by
        rw [Nat.dvd_div_iff_mul_dvd hdP,Nat.dvd_div_iff_mul_dvd hl,mul_comm]
      simp only [he]
    _ = ∑ d∈(P/l).divisors,f d := by
      rw [←Finset.sum_filter,Nat.divisors_filter_dvd_of_dvd hP.ne' hpl]
    _ = Y l := by
      rw [hf _ hpl0]
      dsimp [g]
      rw [Nat.div_div_self hl hP.ne']

/-- Translate arbitrary prescribed coordinates into actual Selberg
weights. All densities on the divisor lattice are nonzero. -/
theorem selberg_prescribe_coordinates (s:BoundingSieve) (Y:ℕ→ℝ) :
    ∃ w:ℕ→ℝ,∀ l, l∣s.prodPrimes →
      (∑ d∈s.prodPrimes.divisors,if l∣d then s.nu d*w d else 0)=Y l := by
  obtain ⟨F,hF⟩:=upper_divisor_coordinates s.prodPrimes
    (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) Y
  refine ⟨fun d=>F d/s.nu d,?_⟩
  intro l hl
  rw [←hF l hl]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs
  · field_simp [s.nu_ne_zero (Nat.dvd_of_mem_divisors hd)]
  · rfl

#print axioms upper_divisor_coordinates
#print axioms selberg_prescribe_coordinates
end Erdos287

namespace Erdos287
/-- Upper-divisor coordinates with an explicit Möbius equation, so the
coefficient at 1 can be normalized by choosing the diagonal targets. -/
theorem upper_divisor_coordinates_normalized (P:ℕ) (hP:0<P) (Y:ℕ→ℝ) :
    ∃ F:ℕ→ℝ,
      (∀ l, l∣P → (∑ d∈P.divisors,if l∣d then F d else 0)=Y l)
      ∧ F 1=∑ d∈P.divisors,(μ d:ℝ)*Y d
      ∧ (∀ d, d∣P → (∀ e, e∣P → d∣e → Y e=0) → F d=0)
      ∧ (∀ d,d∣P→ |F d|≤∑ e∈P.divisors,|Y e|) := by
  classical
  let g:ℕ→ℝ:=fun n=>Y (P/n)
  let f:ℕ→ℝ:=fun n=>∑ x∈n.divisorsAntidiagonal,(μ x.1:ℝ)*g x.2
  have hf:∀ n>0,∑ i∈n.divisors,f i=g n:=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _=>rfl)
  refine ⟨fun d=>f (P/d),?_,?_,?_,?_⟩
  · intro l hl
    have hl0:0<l:=Nat.pos_of_dvd_of_pos hl hP
    have hpl:P/l∣P:=Nat.div_dvd_of_dvd hl
    have hpl0:0<P/l:=Nat.div_pos (Nat.le_of_dvd hP hl) hl0
    calc
      _ = ∑ d∈P.divisors,if l∣P/d then f (P/(P/d)) else 0 :=
        (Nat.sum_div_divisors P (fun d=>if l∣d then f (P/d) else 0)).symm
      _ = ∑ d∈P.divisors,if d∣P/l then f d else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdP:=Nat.dvd_of_mem_divisors hd
        rw [Nat.div_div_self hdP hP.ne']
        have he:(l∣P/d)↔d∣P/l:=by
          rw [Nat.dvd_div_iff_mul_dvd hdP,Nat.dvd_div_iff_mul_dvd hl,mul_comm]
        simp only [he]
      _ = ∑ d∈(P/l).divisors,f d := by
        rw [←Finset.sum_filter,Nat.divisors_filter_dvd_of_dvd hP.ne' hpl]
      _ = Y l := by
        rw [hf _ hpl0]
        dsimp [g]
        rw [Nat.div_div_self hl hP.ne']
  · simp only [Nat.div_one,f,g]
    rw [Nat.sum_divisorsAntidiagonal (fun i j=>(μ i:ℝ)*Y (P/j))]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP.ne']

  · intro d hd hzero
    dsimp [f,g]
    apply Finset.sum_eq_zero
    intro x hx
    have he:x.2∣P/d:=Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP:x.2∣P:=he.trans (Nat.div_dvd_of_dvd hd)
    have hde:d∣P/x.2:=by
      have hh:=Nat.div_dvd_div_left (Nat.div_dvd_of_dvd hd) he
      rwa [Nat.div_div_self hd hP.ne'] at hh
    rw [hzero _ (Nat.div_dvd_of_dvd hxP) hde,mul_zero]

  · intro d hd
    dsimp [f,g]
    let A:Finset (ℕ×ℕ):=(P/d).divisorsAntidiagonal
    let h:ℕ×ℕ→ℕ:=fun x=>P/x.2
    have hsub:A.image h⊆P.divisors:=by
      intro e he
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp he
      have hdiv:x.2∣P:=(Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).trans (Nat.div_dvd_of_dvd hd)
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdiv,hP.ne'⟩
    have hinj:Set.InjOn h A:=by
      intro x hx y hy hxy
      have hx':x.2∣P:=(Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).trans (Nat.div_dvd_of_dvd hd)
      have hy':y.2∣P:=(Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)).trans (Nat.div_dvd_of_dvd hd)
      have h2:x.2=y.2:=(Nat.div_eq_iff_eq_of_dvd_dvd hP.ne' hx' hy').mp hxy
      have hxprod: x.1*x.2=P/d:=(Nat.mem_divisorsAntidiagonal.mp hx).1
      have hyprod: y.1*y.2=P/d:=(Nat.mem_divisorsAntidiagonal.mp hy).1
      have hp:0<y.2:=Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)
      have h1:x.1=y.1:=Nat.eq_of_mul_eq_mul_right hp (by rw [←h2] at hyprod ⊢; exact hxprod.trans hyprod.symm)
      exact Prod.ext h1 h2
    calc
      _≤∑ x∈A,|(μ x.1:ℝ)*Y (h x)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ x∈A,|Y (h x)|:=by
        apply Finset.sum_le_sum
        intro x hx
        rw [abs_mul]
        have hm:|(μ x.1:ℝ)|≤1:=by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=x.1))
        simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg (Y (h x)))
      _=∑ e∈A.image h,|Y e|:=(Finset.sum_image (f:=fun e=>|Y e|) hinj).symm
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>abs_nonneg _)

/-- The normalizing denominator is the sum of the positive Selberg
terms on a chosen nonempty set of squarefree divisors. Möbius inversion
attains exactly its reciprocal as the diagonal main term. -/
theorem selberg_attain_reciprocal_main (s:BoundingSieve) (T:Finset ℕ)
    (hT:T.Nonempty) (hsub:T⊆s.prodPrimes.divisors)
    (hdown:∀ e∈T,∀ d,d∣e→d∈T) :
    ∃ w:ℕ→ℝ,w 1=1 ∧ (∀ d,d∣s.prodPrimes→d∉T→w d=0) ∧ (∀ d,d∣s.prodPrimes→|w d|≤(s.nu d)⁻¹) ∧
      s.mainSum (BoundingSieve.lambdaSquared w)=
        (∑ d∈T,s.selbergTerms d)⁻¹ := by
  classical
  let Z:ℝ:=∑ d∈T,s.selbergTerms d
  have hZ:0<Z:=Finset.sum_pos (fun d hd=>s.selbergTerms_pos (Nat.dvd_of_mem_divisors (hsub hd))) hT
  let Y:ℕ→ℝ:=fun d=>if d∈T then (μ d:ℝ)*s.selbergTerms d/Z else 0
  obtain ⟨F,hF,h1,hzero,habs⟩:=upper_divisor_coordinates_normalized s.prodPrimes
    (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) Y
  let w:ℕ→ℝ:=fun d=>F d/s.nu d
  have hcoord:∀ l, l∣s.prodPrimes →
      (∑ d∈s.prodPrimes.divisors,if l∣d then s.nu d*w d else 0)=Y l:=by
    intro l hl
    rw [←hF l hl]
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs
    · dsimp [w]
      field_simp [s.nu_ne_zero (Nat.dvd_of_mem_divisors hd)]
    · rfl
  have hsq:∀ d∈T,(μ d:ℝ)^2=1:=by
    intro d hd
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_mem_divisors_prodPrimes (hsub hd))
  have hF1:F 1=1:=by
    rw [h1]
    calc
      _ = ∑ d∈T,s.selbergTerms d/Z := by
        simp only [Y,mul_ite,mul_zero]
        rw [←Finset.sum_filter]
        have he:s.prodPrimes.divisors.filter (fun d=>d∈T)=T:=by
          ext d; simp only [Finset.mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
        rw [he]
        apply Finset.sum_congr rfl
        intro d hd
        calc
          _ = ((μ d:ℝ)^2)*s.selbergTerms d/Z := by ring
          _ = _ := by rw [hsq d hd,one_mul]
      _ = 1 := by rw [←Finset.sum_div]; exact div_self hZ.ne'
  refine ⟨w,?_,?_,?_,?_⟩
  · simp [w,hF1,s.nu_mult.map_one]
  · intro d hd hnot
    have hz:F d=0:=hzero d hd (fun e he hde=>by
      have hn:e∉T:=fun heT=>hnot (hdown e heT d hde)
      simp [Y,hn])
    simp [w,hz]
  · intro d hd
    have htotal:∑ e∈s.prodPrimes.divisors,|Y e|=1:=by
      simp only [Y,abs_ite,abs_zero]
      rw [←Finset.sum_filter]
      have he:s.prodPrimes.divisors.filter (fun e=>e∈T)=T:=by
        ext e; simp only [Finset.mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
      rw [he]
      calc
        _=∑ e∈T,s.selbergTerms e/Z:=by
          apply Finset.sum_congr rfl
          intro e he
          have hm:|(μ e:ℝ)|=1:=by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_mem_divisors_prodPrimes (hsub he))
          rw [abs_div,abs_mul,hm,one_mul,abs_of_pos hZ,abs_of_pos (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (hsub he)))]
        _=1:=by rw [←Finset.sum_div]; exact div_self hZ.ne'
    have hh:=habs d hd
    rw [htotal] at hh
    dsimp [w]
    rw [abs_div,abs_of_pos (s.nu_pos_of_dvd_prodPrimes hd),←one_div]
    exact div_le_div_of_nonneg_right hh (s.nu_pos_of_dvd_prodPrimes hd).le
  · rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    calc
      _ = ∑ l∈s.prodPrimes.divisors,(s.selbergTerms l)⁻¹*(Y l)^2 := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hcoord l (Nat.dvd_of_mem_divisors hl)]
      _ = ∑ l∈T,s.selbergTerms l/Z^2 := by
        have he:s.prodPrimes.divisors.filter (fun d=>d∈T)=T:=by
          ext d; simp only [Finset.mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
        simp only [Y,ite_pow,zero_pow (by decide:2≠0),mul_ite,mul_zero]
        rw [←Finset.sum_filter,he]
        apply Finset.sum_congr rfl
        intro l hl
        have hg:0<s.selbergTerms l:=s.selbergTerms_pos (Nat.dvd_of_mem_divisors (hsub hl))
        rw [div_pow,mul_pow,hsq l hl,one_mul]
        field_simp [hg.ne',hZ.ne']
      _ = _ := by
        rw [←Finset.sum_div]
        change Z/Z^2=Z⁻¹
        field_simp [hZ.ne']

#print axioms upper_divisor_coordinates_normalized
#print axioms selberg_attain_reciprocal_main
end Erdos287

namespace Erdos287
/-- With the optimum main-term coordinates, each coefficient can
be bounded by the accumulated absolute weights of the small divisors. -/
theorem selberg_level_error_budget (s:BoundingSieve) (T:Finset ℕ)
    (hT:T.Nonempty) (hsub:T⊆s.prodPrimes.divisors)
    (hdown:∀ e∈T,∀ d,d∣e→d∈T) (E:ℝ) (hE:0≤E)
    (herr:∀ d∈s.prodPrimes.divisors,|s.rem d|≤E) :
    s.siftedSum≤s.totalMass/(∑ d∈T,s.selbergTerms d)
      + E*(∑ d∈T,(s.nu d)⁻¹)^2 := by
  classical
  obtain ⟨w,hw,hzero,habs,hmain⟩:=selberg_attain_reciprocal_main s T hT hsub hdown
  have hbase:=s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw)
  rw [hmain,←div_eq_mul_inv] at hbase
  apply hbase.trans
  apply add_le_add_right
  have hsum:∀ n∈s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w n|≤
        ∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,
          if n=Nat.lcm d1 d2 then |w d1| * |w d2| else 0:=by
    intro n hn
    unfold BoundingSieve.lambdaSquared
    calc
      _≤∑ d1∈n.divisors,|∑ d2∈n.divisors,if n=Nat.lcm d1 d2 then w d1*w d2 else 0|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ d1∈n.divisors,∑ d2∈n.divisors,if n=Nat.lcm d1 d2 then |w d1| * |w d2| else 0:=by
        apply Finset.sum_le_sum
        intro d1 hd1
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro d2 hd2
        split_ifs <;> simp [abs_mul]
      _≤_:=by
        have hs:n.divisors⊆s.prodPrimes.divisors:=by
          intro d hd
          exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hn),s.prodPrimes_ne_zero⟩
        apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>Finset.sum_nonneg (fun _ _=>by split_ifs <;> positivity)))
        apply Finset.sum_le_sum
        intro d1 hd1
        exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>by split_ifs <;> positivity)
  have herr':s.errSum (BoundingSieve.lambdaSquared w)≤E*(∑ d∈s.prodPrimes.divisors,|w d|)^2:=by
    unfold BoundingSieve.errSum
    calc
      _≤∑ n∈s.prodPrimes.divisors,E*(∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,
          if n=Nat.lcm d1 d2 then |w d1| * |w d2| else 0):=by
        apply Finset.sum_le_sum
        intro n hn
        rw [mul_comm E]
        exact mul_le_mul (hsum n hn) (herr n hn) (abs_nonneg _) (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>by split_ifs <;> positivity)))
      _=E*(∑ d∈s.prodPrimes.divisors,|w d|)^2:=by
        rw [←Finset.mul_sum]
        congr 1
        calc
          _ = ∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,∑ n∈s.prodPrimes.divisors,
              if n=Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro d1 hd1
            rw [Finset.sum_comm]
          _ = ∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,|w d1| * |w d2| := by
            apply Finset.sum_congr rfl
            intro d1 hd1
            apply Finset.sum_congr rfl
            intro d2 hd2
            rw [Finset.sum_ite_eq_of_mem']
            exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2),s.prodPrimes_ne_zero⟩
          _ = _ := by rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hweight:∑ d∈s.prodPrimes.divisors,|w d|≤∑ d∈T,(s.nu d)⁻¹:=by
    calc
      _=∑ d∈T,|w d|:=by
        symm
        apply Finset.sum_subset hsub
        intro d hd hn
        rw [hzero d (Nat.dvd_of_mem_divisors hd) hn,abs_zero]
      _≤_:=Finset.sum_le_sum (fun d hd=>habs d (Nat.dvd_of_mem_divisors (hsub hd)))
  exact herr'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hweight _) hE)
#print axioms selberg_level_error_budget
end Erdos287
