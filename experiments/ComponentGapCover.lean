module
public import ComponentMassGrid
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Disjoint quotient-graph edges have individually required mass at least
the smaller of their endpoint quanta, when at least one component is active. -/
theorem component_edge_mass_min (x y q r : ℚ)
    (hx : 0≤x) (hy : 0≤y)
    (hqx : x=0∨q≤x) (hry : y=0∨r≤y)
    (ha : 0<x∨0<y) :
    min q r≤x+y := by
  rcases ha with h|h
  · rcases hqx with hz|hq
    · linarith
    · have := min_le_left q r
      linarith
  · rcases hry with hz|hr
    · linarith
    · have := min_le_right q r
      linarith

/-- A disjoint matching of quotient edges gives an additive mass obstruction.
No common denominator for the different quanta is required. -/
theorem component_matching_mass {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x q r y : ι→ℚ)
    (hx : ∀ i∈S,0≤x i) (hy : ∀ i∈S,0≤y i)
    (hqx : ∀ i∈S,x i=0∨q i≤x i)
    (hry : ∀ i∈S,y i=0∨r i≤y i)
    (ha : ∀ i∈S,0<x i∨0<y i) :
    (∑ i∈S,min (q i) (r i))≤∑ i∈S,(x i+y i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact component_edge_mass_min _ _ _ _ (hx i hi) (hy i hi) (hqx i hi) (hry i hi) (ha i hi)

/-- A component with reciprocal grid 1/(2^h) costs at least that much mass
if active. Hence at most 2^j active components with h≤j can fit in mass one. -/
theorem dyadic_active_cardinality {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι→ℚ) (h : ι→ℕ) (j : ℕ)
    (hl : ∀ i∈S,0<x i)
    (hh : ∀ i∈S,h i≤j)
    (hg : ∀ i∈S,IsIntegralQ ((2:ℚ)^(h i)*x i))
    (ht : (∑ i∈S,x i)≤1) :
    S.card≤2^j := by
  have hp : (0:ℚ)<2^j := by positivity
  have hb : ∀ i∈S, 1/(2:ℚ)^j≤x i := by
    intro i hi
    have hp' : (0:ℚ)<2^(h i) := by positivity
    have hmin := grid_positive_minimum ((2:ℚ)^(h i)) (x i) hp' (hl i hi) (hg i hi)
    have hle : (2:ℚ)^(h i)≤2^j := by exact pow_le_pow_right₀ (by norm_num) (hh i hi)
    exact (one_div_le_one_div_of_le hp' hle).trans hmin
  have hs : (∑ i∈S,(1/(2:ℚ)^j))≤∑ i∈S,x i := Finset.sum_le_sum hb
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hu : (S.card:ℚ)*(1/(2:ℚ)^j)≤1 := hs.trans ht
  have hc : (S.card:ℚ)≤2^j := by
    have hdiv : (S.card:ℚ)/(2:ℚ)^j≤1 := by simpa [div_eq_mul_inv] using hu
    simpa using (div_le_iff₀ hp).mp hdiv
  exact_mod_cast hc

/-- A component all of whose candidates share a common odd factor G and
whose largest dyadic factor is P has minimum mass 1/P if active.
If its capacity is bounded by m/a and G*P≤b, this bounds G. -/
theorem grid_common_factor_bound (x a b G P m : ℚ)
    (ha : 0<a) (hb : 0<b) (hG : 0<G) (hP : 0<P)
    (hx : 0<x) (hg : IsIntegralQ (P*x))
    (hcap : x≤m/a) (hsize : G*P≤b) :
    a*G≤b*m := by
  have hmin := grid_positive_minimum P x hP hx hg
  have h1 : a≤m*P := by
    have h := hmin.trans hcap
    -- direct positive cross multiplication
    have h' : 1≤(m/a)*P := (div_le_iff₀ hP).mp h
    have h'' : a≤((m/a)*P)*a := by simpa using mul_le_mul_of_nonneg_right h' (le_of_lt ha)
    calc
      a≤((m/a)*P)*a := h''
      _=m*P:=by field_simp
  have hm : 0≤m := by
    have h := (le_div_iff₀ ha).mp hcap
    exact le_trans (le_of_lt (mul_pos hx ha)) h
  calc
    a*G≤(m*P)*G := mul_le_mul_of_nonneg_right h1 (le_of_lt hG)
    _=m*(G*P):=by ring
    _≤m*b:=mul_le_mul_of_nonneg_left hsize hm
    _=b*m:=by ring

#print axioms component_edge_mass_min
#print axioms component_matching_mass
#print axioms dyadic_active_cardinality
#print axioms grid_common_factor_bound
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- Sum of local costs on a disjoint pair family, with an explicitly
certified embedding into the global component set. -/
theorem matching_global_budget {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (E : Finset ι) (T : Finset κ) (l r : ι→κ) (x q : κ→ℚ)
    (hl : Set.InjOn l E) (hr : Set.InjOn r E)
    (hdl : Disjoint (E.image l) (E.image r))
    (hlt : E.image l⊆T) (hrt : E.image r⊆T)
    (hx : ∀ k∈T,0≤x k) (hg : ∀ k∈T,x k=0∨q k≤x k)
    (ha : ∀ i∈E,0<x (l i)∨0<x (r i))
    (ht : (∑ k∈T,x k)≤1) :
    (∑ i∈E,min (q (l i)) (q (r i)))≤1 := by
  have hml : ∀ i∈E,l i∈T := fun i hi=>hlt (Finset.mem_image_of_mem l hi)
  have hmr : ∀ i∈E,r i∈T := fun i hi=>hrt (Finset.mem_image_of_mem r hi)
  have hcost := component_matching_mass E (fun i=>x (l i)) (fun i=>q (l i))
      (fun i=>q (r i)) (fun i=>x (r i))
      (fun i hi=>hx _ (hml i hi)) (fun i hi=>hx _ (hmr i hi))
      (fun i hi=>hg _ (hml i hi)) (fun i hi=>hg _ (hmr i hi)) ha
  have hsum : (∑ i∈E,(x (l i)+x (r i)))≤∑ k∈T,x k := by
    rw [Finset.sum_add_distrib, ←Finset.sum_image hl, ←Finset.sum_image hr, ←Finset.sum_union hdl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hlt hrt) (fun k hk _=>hx k hk)
  exact hcost.trans (hsum.trans ht)
#print axioms matching_global_budget
end Erdos287
