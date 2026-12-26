import FrozenRowsBracket
import FrozenSupportActual
open scoped BigOperators
namespace ConditionedHoles
/-- Actual cleared prime-power rows meet the abstract frozen-spacing
and weight-preservation hypotheses, when their carrier progressions
are sufficiently far apart within each row. -/
theorem actual_frozen_rows_bracket {R : Type*} [DecidableEq R]
    (rows : Finset R) (p e k : R→ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (F0 F : Finset ℕ)
    (hrow : ∀ r∈rows,(p r).Prime ∧ p r^e r≤b ∧ b < p r^(e r+1) ∧ 0 < k r ∧ k r≤e r ∧
      60*rows.card+2 < p r^(e r-k r+1))
    (hab : a≤b) (ha : 0 < a) (hv : StrictMono v)
    (hFgap : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F)
    (hF0 : ∀ d∈F0,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    -- use a single fixed universal LCM
    (D : ℕ) (hD : D=(Finset.Icc 1 b).lcm id)
    (mark : R→Finset ℕ) (hmark : ∀ r∈rows,mark r=(Finset.Icc 1 b).filter (fun n=>¬p r^k r∣D/n))
    (S : Finset ℕ) (hS : S=rows.biUnion mark)
    (hV : ∀ i < N,allowed F a b (v i) ∧ v i∉S)
    (hcover : ∀ n,allowed F a b n → n∉S → ∃ i < N,v i=n)
    (hF : F⊆F0∪S)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (T : ℚ) (hlo : (∑ n∈keep F a b v y,(1:ℚ)/n)≤T)
    (hhi : T≤∑ n∈keep F a b v x,(1:ℚ)/n) :
    ∃ z,feasible v N h z ∧ gapSafe (keep F a b v z) a b ∧
      (keep F a b v z).card=b-a+1-F.card-h ∧
      (∀ r∈rows,(∑ n∈keep F a b v z,(D/n:ℕ))%p r^k r=(∑ n∈keep F a b v x,(D/n:ℕ))%p r^k r) ∧
      0≤T-(∑ n∈keep F a b v z,(1:ℚ)/n) ∧
      T-(∑ n∈keep F a b v z,(1:ℚ)/n)≤((60*(rows.card+1):ℕ):ℚ)/((a+1:ℕ):ℚ)^2 := by
  classical
  have hDpos : D≠0 := by rw [hD]; simp [Finset.lcm_eq_zero_iff]
  have hsep : ∀ r∈rows,∀ u∈mark r,∀ t∈mark r,u < t → u+60*rows.card+2 < t := by
    intro r hr u hu t ht hut
    obtain ⟨hp,hlo,hhi,hk,hke,hQ⟩ := hrow r hr
    rw [hmark r hr] at hu ht
    obtain ⟨hu1,hu2⟩ := Finset.mem_filter.mp hu
    obtain ⟨ht1,ht2⟩ := Finset.mem_filter.mp ht
    have he : D.factorization (p r)=e r := by rw [hD]; exact universal_lcm_factorization b (p r) (e r) hp hlo hhi
    have hdu : u∣D := by rw [hD]; exact Finset.dvd_lcm (f:=id) hu1
    have hdt : t∣D := by rw [hD]; exact Finset.dvd_lcm (f:=id) ht1
    have h := frozen_row_spacing D u t (p r) (e r) (k r) hp hDpos
      (by have := (Finset.mem_Icc.mp hu1).1;omega)
      (by have := (Finset.mem_Icc.mp ht1).1;omega) hdu hdt he hk hke hut hu2 ht2
    omega
  -- Embed all modular rows into one product group, even when moduli vary.
  let G := ∀ r : R,ZMod (p r^k r)
  let w : R→ℕ→G := fun r n t=>if t=r then (D/n:ℕ) else 0
  have hw : ∀ r∈rows,∀ n∈Finset.Icc a b,w r n≠0 → n∈S := by
    intro r hr n hn hne
    have hrowN : ¬p r^k r∣D/n := by
      intro hd
      apply hne
      funext t
      by_cases ht:t=r
      · subst t
        simp [w]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
      · simp [w,ht]; rfl
    rw [hS]
    apply Finset.mem_biUnion.mpr
    refine ⟨r,hr,?_⟩
    rw [hmark r hr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1;omega,(Finset.mem_Icc.mp hn).2⟩,hrowN⟩
  -- A dependent product group need not have DecidableEq globally;
  -- classical supplies it for this finite reasoning.
  obtain ⟨z,hz,hzg,hzc,heq,hlo',hhi'⟩ := frozen_class_bracket rows mark F0 F S a b N h v w hab hv hFgap hV hcover hF0 hF (by rw [hS]) hsep hw x y hx hy T hlo hhi
  refine ⟨z,hz,hzg,hzc,?_,hlo',hhi'⟩
  intro r hr
  have hh : (∑ n∈keep F a b v z,w r n) r=(∑ n∈keep F a b v x,w r n) r := congrFun (heq r hr) r
  rw [Finset.sum_apply,Finset.sum_apply] at hh
  simp only [w,if_pos rfl,←Nat.cast_sum] at hh
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
#print axioms actual_frozen_rows_bracket
end ConditionedHoles
