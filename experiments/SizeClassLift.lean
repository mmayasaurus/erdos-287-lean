module
public import SignedCountLowBits
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287
/-- A lifted weight may have any specified residue modulo p while
being 1 modulo q. Then a subset sum encodes both the original
sum residue and its cardinality class. -/
def subsetSumSize : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | w::ws => subsetSumSize ws ++ (subsetSumSize ws).map (fun x=>(w+x.1,x.2+1))
theorem subsetSumSize_sum (ws : List Nat) :
    (subsetSumSize ws).map Prod.fst=allSubsetSums ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [subsetSumSize,allSubsetSums,List.map_append,List.map_map,←ih]; rfl
theorem subsetSumSize_class (q : Nat) (ws : List Nat) (h : ∀ w∈ws,w%q=1%q) :
    ∀ x∈subsetSumSize ws,x.1%q=x.2%q := by
  induction ws with
  | nil => intro x hx; simp [subsetSumSize] at hx; subst x; rfl
  | cons w ws ih =>
    intro x hx
    rw [subsetSumSize] at hx
    have hh := ih (fun y hy=>h y (by simp [hy]))
    rcases List.mem_append.mp hx with hx|hx
    · exact hh x hx
    · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
      have hw := h w (by simp)
      have hys := hh y hy
      simp only
      rw [Nat.add_mod,hw,hys,Nat.add_mod y.2 1 q,Nat.add_comm]
#print axioms subsetSumSize_sum
#print axioms subsetSumSize_class
end Erdos287
namespace Erdos287
/-- Congruence modulo the lift modulus implies both constituent
congruences when the lift modulus is their product. -/
theorem product_mod_projects (p q a r : Nat) (h : a%(p*q)=r%(p*q)) :
    a%p=r%p ∧ a%q=r%q := by
  constructor
  · have h1 := congrArg (·%p) h
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q)] using h1
  · have h1 := congrArg (·%q) h
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q p)] using h1
#print axioms product_mod_projects
end Erdos287
namespace Erdos287
/-- Two residues below pq with equal projections agree if p,q
are coprime. -/
theorem sizeClass_unique (p q a b : Nat) (hc : p.Coprime q)
    (ha : a<p*q) (hb : b<p*q) (h1 : a%p=b%p) (h2 : a%q=b%q) : a=b := by
  have hm : a%(p*q)=b%(p*q) := by
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
#print axioms sizeClass_unique
end Erdos287
namespace Erdos287
/-- Full logical equivalence: the CRT target in the product modulus
matches both requested original residue and size class. -/
theorem lifted_class_iff (p q r t : Nat) (hc : p.Coprime q)
    (hp : 0<p) (hq : 0<q) (ht : t<p*q)
    (ws : List Nat) (hw : ∀ w∈ws,w%q=1%q)
    (x : Nat×Nat) (hx : x∈subsetSumSize ws) :
    x.1%(p*q)=t ↔ x.1%p=t%p ∧ x.2%q=t%q := by
  have hc' := subsetSumSize_class q ws hw x hx
  constructor
  · intro h
    have he := product_mod_projects p q x.1 t (by rwa [Nat.mod_eq_of_lt ht])
    exact ⟨he.1,hc'.symm.trans he.2⟩
  · intro h
    apply sizeClass_unique p q _ _ hc (Nat.mod_lt _ (Nat.mul_pos hp hq)) ht
    · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q)]
      exact h.1
    · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q p),hc']
      exact h.2
#print axioms lifted_class_iff
end Erdos287
