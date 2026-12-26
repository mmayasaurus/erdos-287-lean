import DigitReserveBudget
open scoped BigOperators
namespace Erdos287

/-- The width cost is the worst chosen witness, not the mass of the
whole available pool. This strictly strengthens digit refinement. -/
theorem bounded_digit_refine (C R:Finset ℕ) (w:ℕ→ℕ) (a b p H:ℕ)
    (hp:0<p) (hdis:Disjoint C R)
    (hscale:∀ i∈C,p∣w i)
    (hold:attainsInterval C (fun i=>w i/p) a b)
    (hres:∀ r<p,∃ S⊆R,(∑ i∈S,w i)%p=r ∧ ∑ i∈S,w i≤H) :
    attainsInterval (C∪R) w (p*a+H) (p*b) := by
  classical
  intro n hn hnb
  obtain ⟨S,hS,hs,hsum⟩ := hres (n%p) (Nat.mod_lt _ hp)
  have hsn:∑ i∈S,w i≤n:=by omega
  have hmod:p∣n-(∑ i∈S,w i) := (Nat.modEq_iff_dvd' hsn).mp hs
  let m:=(n-(∑ i∈S,w i))/p
  have hm:p*m=n-(∑ i∈S,w i) := Nat.mul_div_cancel' hmod
  have hma:a≤m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [hm]
    omega
  have hmb:m≤b := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [hm]
    omega
  obtain ⟨T,hT,ht⟩ := hold m hma hmb
  have hsumT:∑ i∈T,w i=p*m := by
    rw [←ht,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (Nat.mul_div_cancel' (hscale i (hT hi))).symm
  refine ⟨T∪S,Finset.union_subset (hT.trans Finset.subset_union_left) (hS.trans Finset.subset_union_right),?_⟩
  rw [Finset.sum_union (hdis.mono hT hS),hsumT,hm]
  omega

/-- Grouping a large reserve into residue menus controls the loss
of attainable width as the grid is refined. -/
theorem group_digit_refine (C:Finset ℕ) (L:List (Finset ℕ)) (w:ℕ→ℕ) (a b p H:ℕ)
    (hp:p.Prime) (hd:Disjoint C (L.toFinset.biUnion id)) (hL:L.Pairwise Disjoint)
    (hscale:∀ i∈C,p∣w i) (hold:attainsInterval C (fun i=>w i/p) a b)
    (hinj:∀ D∈L,Set.InjOn (fun i:ℕ=>(w i:ZMod p)) D)
    (hnz:∀ D∈L,∀ i∈D,(w i:ZMod p)≠0)
    (hsize:p≤(L.map Finset.card).sum+1)
    (hH:∀ D∈L,∀ i∈D,w i≤H) :
    attainsInterval (C∪L.toFinset.biUnion id) w (p*a+L.length*H) (p*b) :=
  bounded_digit_refine C _ w a b p _ hp.pos hd hscale hold
    (digit_reserve_mass_cost p hp w L H hL hinj hnz hsize hH)
#print axioms bounded_digit_refine
#print axioms group_digit_refine
end Erdos287
