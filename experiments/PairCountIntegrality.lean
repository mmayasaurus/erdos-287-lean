module
public import AdaptiveCarry
public import DivisorStaircase
@[expose] public section
namespace Erdos287

def IsIntegralQ (x : ℚ) : Prop := ∃ z : ℤ,x=(z:ℚ)

theorem integral_add_propagate (x y : ℚ) (hx : IsIntegralQ x)
    (hxy : IsIntegralQ (x+y)) : IsIntegralQ y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hxy
  refine ⟨b-a,?_⟩
  push_cast
  linarith

theorem integral_unit_binary (x : ℚ) (hx : IsIntegralQ x)
    (hl : 0≤x) (hu : x≤1) : x=0∨x=1 := by
  obtain ⟨z,rfl⟩ := hx
  have h0 : 0≤z := by exact_mod_cast hl
  have h1 : z≤1 := by exact_mod_cast hu
  have h : z=0∨z=1 := by omega
  rcases h with rfl|rfl <;> simp

/-- Any nonintegral endpoint of an integer pair-sum edge forces
the other endpoint to be strictly fractional, and the sum is one. -/
theorem fractional_pair_sum_one (x y : ℚ) (hx : ¬IsIntegralQ x)
    (hlx : 0≤x) (hux : x≤1) (hly : 0≤y) (huy : y≤1)
    (hxy : IsIntegralQ (x+y)) :
    ¬IsIntegralQ y ∧ x+y=1 := by
  have hy : ¬IsIntegralQ y := fun h=>hx (integral_add_propagate y x h (by rwa [add_comm]))
  obtain ⟨z,hz⟩ := hxy
  have h0 : 0<z := by
    have hx0 : 0<x := lt_of_le_of_ne hlx (fun h=>hx ⟨0,by simpa using h.symm⟩)
    exact_mod_cast (show (0:ℚ)<z by linarith)
  have h1 : z<2 := by
    have hx1 : x<1 := lt_of_le_of_ne hux (fun h=>hx ⟨1,by simpa using h⟩)
    exact_mod_cast (show (z:ℚ)<2 by linarith)
  have he : z=1 := by omega
  exact ⟨hy,by simpa [he] using hz⟩

/-- A walk in the integer-pair graph transports integrality.
The points may be any denominators, not necessarily adjacent. -/
def pairWalk (x : ℕ→ℚ) : ℕ→List ℕ→Prop
  | _,[] => True
  | a,b::bs => IsIntegralQ (x a+x b) ∧ pairWalk x b bs

theorem integral_walk (x : ℕ→ℚ) (a : ℕ) (L : List ℕ)
    (h : pairWalk x a L) (ha : IsIntegralQ (x a)) :
    ∀ b∈a::L,IsIntegralQ (x b) := by
  induction L generalizing a with
  | nil => intro b hb; simp at hb; subst b; exact ha
  | cons b L ih =>
    intro d hd
    change IsIntegralQ (x a+x b) ∧ pairWalk x b L at h
    rcases List.mem_cons.mp hd with rfl|hrest
    · exact ha
    · exact ih b h.2 (integral_add_propagate _ _ ha h.1) d hrest

/-- Fractional walk endpoints alternate between x and 1−x.
The head fractional assumption prevents an integer branch. -/
theorem fractional_walk_alternation (x : ℕ→ℚ) (a : ℕ) (L : List ℕ)
    (h : pairWalk x a L)
    (hbox : ∀ d∈a::L,0≤x d∧x d≤1)
    (ha : ¬IsIntegralQ (x a)) :
    x ((a::L).getLast (by simp))=if L.length%2=0 then x a else 1-x a := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    change IsIntegralQ (x a+x b) ∧ pairWalk x b L at h
    have haBox := hbox a (by simp)
    have hbBox := hbox b (by simp)
    obtain ⟨hb,hpair⟩ := fractional_pair_sum_one _ _ ha haBox.1 haBox.2 hbBox.1 hbBox.2 h.1
    have ht := ih b h.2 (fun d hd=>hbox d (by simp [hd])) hb
    simp only [List.getLast_cons_cons,List.length_cons] at *
    rw [ht]
    have hm := Nat.mod_lt L.length (by decide : 0<2)
    have hcases : L.length%2=0∨L.length%2=1 := by omega
    rcases hcases with h0|h1
    · have hnext : (L.length+1)%2=1 := by omega
      simp [h0,hnext]
      linarith
    · have hnext : (L.length+1)%2=0 := by omega
      simp [h1,hnext]
      linarith

/-- A fractional odd closed walk forces a half-integral anchor. -/
theorem fractional_odd_cycle (x : ℕ→ℚ) (a : ℕ) (L : List ℕ)
    (h : pairWalk x a L)
    (hbox : ∀ d∈a::L,0≤x d∧x d≤1)
    (ha : ¬IsIntegralQ (x a))
    (hodd : L.length%2=1)
    (hclose : (a::L).getLast (by simp)=a) :
    x a=1/2 := by
  have h' := fractional_walk_alternation x a L h hbox ha
  rw [hclose,hodd] at h'
  norm_num at h'
  linarith

/-- A fractional pair component whose alternate sides both
contain a physical adjacent pair must also be half-integral. -/
theorem alternating_adjacent_half (r : ℚ) (h₁ : 1≤r+r)
    (h₂ : 1≤(1-r)+(1-r)) : r=1/2 := by linarith

#print axioms integral_add_propagate
#print axioms fractional_pair_sum_one
#print axioms integral_walk
#print axioms fractional_walk_alternation
#print axioms fractional_odd_cycle
#print axioms alternating_adjacent_half
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- All divisor-incidence group counts can be imposed on the
fractional model through integer differences of staircase rows. -/
theorem fractional_floor_increment (n t : ℕ) (W : ℕ→ℕ) (x : ℕ→ℚ)
    (hp : ∀ j<n,0<W j) :
    (∑ j∈Finset.range n,(((t+1)/W j:ℕ):ℚ)*(x j))-
      (∑ j∈Finset.range n,((t/W j:ℕ):ℚ)*(x j))=
      ∑ j∈Finset.range n,if W j∣t+1 then x j else 0 := by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h := floor_step (W j) t (hp j (Finset.mem_range.mp hj))
  rw [h]
  by_cases hd : W j∣t+1 <;> simp [hd,Nat.cast_add]; ring

theorem fractional_divisor_group_integral (n t : ℕ) (W : ℕ→ℕ) (x : ℕ→ℚ)
    (hp : ∀ j<n,0<W j)
    (h₁ : IsIntegralQ (∑ j∈Finset.range n,((t/W j:ℕ):ℚ)*(x j)))
    (h₂ : IsIntegralQ (∑ j∈Finset.range n,(((t+1)/W j:ℕ):ℚ)*(x j))) :
    IsIntegralQ (∑ j∈Finset.range n,if W j∣t+1 then x j else 0) := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  rw [←fractional_floor_increment n t W x hp,hb,ha]
  exact ⟨b-a,by push_cast; rfl⟩

/-- At t=2u in a candidate interval [a,b] with b<3a, the only
candidate divisors of t are u and 2u (if both are inside). -/
theorem divisor_double_group (a b u d : ℕ)
    (_ha : 0<a) (hb : b<3*a) (hu : a≤u) (hu2 : 2*u≤b)
    (hd : a≤d∧d≤b) (hdiv : d∣2*u) :
    d=u∨d=2*u := by
  obtain ⟨k,hk⟩ := hdiv
  have h1 : 0<k := by
    by_contra! H
    have he : k=0 := by omega
    rw [he,Nat.mul_zero] at hk
    omega
  have h2 : k≤2 := by
    by_contra! H
    have hh := Nat.mul_le_mul hd.1 (by omega : 3≤k)
    rw [←hk] at hh
    omega
  have hkcases : k=1∨k=2 := by omega
  rcases hkcases with rfl|rfl
  · simp at hk; omega
  · omega

#print axioms fractional_floor_increment
#print axioms fractional_divisor_group_integral
#print axioms divisor_double_group
end Erdos287

namespace Erdos287
/-- The three-cycle case explicitly demonstrates why pair-count
integrality does not automatically mean binary coordinates. -/
theorem triangle_half_or_binary (a b c : ℚ)
    (ha : 0≤a∧a≤1) (hb : 0≤b∧b≤1) (hc : 0≤c∧c≤1)
    (hab : IsIntegralQ (a+b)) (hbc : IsIntegralQ (b+c)) (hca : IsIntegralQ (c+a)) :
    ((a=0∨a=1)∧(b=0∨b=1)∧(c=0∨c=1)) ∨ (a=1/2∧b=1/2∧c=1/2) := by
  by_cases hai : IsIntegralQ a
  · have hbi := integral_add_propagate a b hai hab
    have hci := integral_add_propagate b c hbi hbc
    exact Or.inl ⟨integral_unit_binary a hai ha.1 ha.2,
      integral_unit_binary b hbi hb.1 hb.2,integral_unit_binary c hci hc.1 hc.2⟩
  · obtain ⟨hbi,h1⟩ := fractional_pair_sum_one a b hai ha.1 ha.2 hb.1 hb.2 hab
    obtain ⟨hci,h2⟩ := fractional_pair_sum_one b c hbi hb.1 hb.2 hc.1 hc.2 hbc
    obtain ⟨_,h3⟩ := fractional_pair_sum_one c a hci hc.1 hc.2 ha.1 ha.2 hca
    exact Or.inr ⟨by linarith,by linarith,by linarith⟩

/-- Halved selection weights at a unique highest dyadic layer
can be ruled out by the exact cleared integer target. -/
theorem half_site_parity_obstruction (D : ℕ) (w : ℕ→ℕ) (S : List ℕ) (a : ℕ)
    (ha : w a%2=1)
    (hrest : ∀ d∈S,2∣w d) :
    w a+(S.map w).sum≠2*D := by
  intro h
  have hs : 2∣(S.map w).sum := by
    have helper : ∀ L : List ℕ,(∀ d∈L,2∣w d)→2∣(L.map w).sum := by
      intro L
      induction L with
      | nil => simp
      | cons d L ih =>
        intro hL
        simp only [List.map_cons,List.sum_cons]
        exact Nat.dvd_add (hL d (by simp)) (ih (fun x hx=>hL x (by simp [hx])))
    exact helper S hrest
  have hsum : 2∣w a+(S.map w).sum := by rw [h];exact dvd_mul_right _ _
  have hw := (Nat.dvd_add_iff_left hs).mpr hsum
  have hz := Nat.mod_eq_zero_of_dvd hw
  omega
#print axioms triangle_half_or_binary
#print axioms half_site_parity_obstruction
end Erdos287

namespace Erdos287
/-- Concrete overlapping divisor groups, all inside [10,27].
The three chosen thresholds produce a triangle, not a chain. -/
theorem arithmetic_pair_triangle27 :
    ((List.range' 10 18).filter (fun d=>decide (d∣30)))=[10,15] ∧
    ((List.range' 10 18).filter (fun d=>decide (d∣50)))=[10,25] ∧
    ((List.range' 10 18).filter (fun d=>decide (d∣75)))=[15,25] := by decide +kernel

/-- Integral pair counts and retention of one endpoint already
force binary choices throughout this triangle. -/
theorem arithmetic_triangle_anchor (x : ℕ→ℚ)
    (h10 : x 10=1)
    (hbox : ∀ d,10≤d→d≤27→0≤x d∧x d≤1)
    (h30 : IsIntegralQ (x 10+x 15))
    (h50 : IsIntegralQ (x 10+x 25)) :
    (x 15=0∨x 15=1)∧(x 25=0∨x 25=1) := by
  have hi : IsIntegralQ (x 10) := ⟨1,by simpa using h10⟩
  exact ⟨integral_unit_binary _ (integral_add_propagate _ _ hi h30)
      (hbox 15 (by decide) (by decide)).1 (hbox 15 (by decide) (by decide)).2,
    integral_unit_binary _ (integral_add_propagate _ _ hi h50)
      (hbox 25 (by decide) (by decide)).1 (hbox 25 (by decide) (by decide)).2⟩

#print axioms arithmetic_pair_triangle27
#print axioms arithmetic_triangle_anchor
end Erdos287

namespace Erdos287
/-- On an odd component, every reachable site is either binary
(if the anchor is integral) or exactly one half. -/
theorem odd_component_reachable (x : ℕ→ℚ) (a : ℕ) (cycle path : List ℕ)
    (hc : pairWalk x a cycle) (hp : pairWalk x a path)
    (hcbox : ∀ d∈a::cycle,0≤x d∧x d≤1)
    (hpbox : ∀ d∈a::path,0≤x d∧x d≤1)
    (hodd : cycle.length%2=1) (hclose : (a::cycle).getLast (by simp)=a) :
    let b := (a::path).getLast (by simp)
    (x b=0∨x b=1)∨x b=1/2 := by
  dsimp
  by_cases hi : IsIntegralQ (x a)
  · have hb : (a::path).getLast (by simp)∈a::path := List.getLast_mem _
    exact Or.inl (integral_unit_binary _ (integral_walk x a path hp hi _ hb)
      (hpbox _ hb).1 (hpbox _ hb).2)
  · have ha := fractional_odd_cycle x a cycle hc hcbox hi hodd hclose
    have ht := fractional_walk_alternation x a path hp hpbox hi
    rw [ha] at ht
    right
    split at ht <;> linarith
#print axioms odd_component_reachable
end Erdos287
