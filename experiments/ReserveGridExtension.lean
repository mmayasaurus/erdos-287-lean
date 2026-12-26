import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

def attainsInterval (C:Finset ℕ) (w:ℕ→ℕ) (a b:ℕ) : Prop :=
  ∀ n, a≤n→n≤b→∃ S⊆C,∑ i∈S,w i=n

/-- One new site extends a complete integer grid interval when its
translated copy touches the old interval without a gap. -/
theorem reserve_width_extend (C:Finset ℕ) (w:ℕ→ℕ) (a b i:ℕ)
    (hi:i∉C) (hab:a≤b) (hwidth:w i≤b-a+1)
    (h:attainsInterval C w a b) :
    attainsInterval (insert i C) w a (b+w i) := by
  intro n hn hnb
  by_cases hle:n≤b
  · obtain ⟨S,hS,hs⟩:=h n hn hle
    exact ⟨S,hS.trans (Finset.subset_insert _ _),hs⟩
  · have ha:a≤n-w i:=by omega
    have hb:n-w i≤b:=by omega
    obtain ⟨S,hS,hs⟩:=h (n-w i) ha hb
    have hi':i∉S:=fun hh=>hi (hS hh)
    refine ⟨insert i S,Finset.insert_subset_insert _ hS,?_⟩
    rw [Finset.sum_insert hi',hs]
    omega

/-- A digit reserve covers all residues of the new modulus. Its mass
cost only shrinks the covered interval by its total weight.
Weights are measured on the finer grid and the old reserve is scaled. -/
theorem reserve_digit_refine (C R:Finset ℕ) (w:ℕ→ℕ) (a b p:ℕ)
    (hp:0<p) (hdis:Disjoint C R)
    (hscale:∀ i∈C,p∣w i)
    (hold:attainsInterval C (fun i=>w i/p) a b)
    (hres:∀ r<p,∃ S⊆R,(∑ i∈S,w i)%p=r) :
    attainsInterval (C∪R) w (p*a+(∑ i∈R,w i)) (p*b) := by
  classical
  intro n hn hnb
  obtain ⟨S,hS,hs⟩ := hres (n%p) (Nat.mod_lt _ hp)
  have hsum:∑ i∈S,w i≤∑ i∈R,w i :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>Nat.zero_le _)
  have hsn:∑ i∈S,w i≤n:=by omega
  have hmod:p∣n-(∑ i∈S,w i) :=
    (Nat.modEq_iff_dvd' hsn).mp hs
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

/-- Repeated width extensions preserve a whole attainable interval.
The hypotheses are checked sequentially, not by assuming all
reserve weights are less than the initial width. -/
theorem reserve_width_family (L:List ℕ) (C:Finset ℕ) (w:ℕ→ℕ) (a b:ℕ)
    (hab:a≤b) (h:attainsInterval C w a b)
    (hn:L.Nodup) (hd:∀ i∈L,i∉C)
    (hw:∀ j (hj:j<L.length),w (L[j]'hj)≤b-a+1+∑ i∈(L.take j).toFinset,w i) :
    attainsInterval (C∪L.toFinset) w a (b+∑ i∈L.toFinset,w i) := by
  induction L generalizing C b with
  | nil=>simpa using h
  | cons i L ih=>
    have hi:i∉C:=hd i (by simp)
    have hwidth:w i≤b-a+1 := by
      have hh := hw 0 (by simp)
      change w i≤b-a+1+∑ k∈((i::L).take 0).toFinset,w k at hh
      simpa using hh
    have h' := reserve_width_extend C w a b i hi hab hwidth h
    have hnodup := List.nodup_cons.mp hn
    have hd' : ∀ j∈L,j∉insert i C := by
      intro j hj
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun he=>hnodup.1 (he ▸ hj),hd j (by simp [hj])⟩
    have hw' : ∀ j (hj:j<L.length),w (L[j]'hj)≤b+w i-a+1+∑ k∈(L.take j).toFinset,w k := by
      intro j hj
      have hh := hw (j+1) (by simp; omega)
      simp only [List.getElem_cons_succ,List.take_succ_cons,List.toFinset_cons] at hh
      have hnot:i∉(L.take j).toFinset:=fun h=>hnodup.1 (List.mem_of_mem_take (List.mem_toFinset.mp h))
      rw [Finset.sum_insert hnot] at hh
      omega
    have hh := ih (insert i C) (b+w i) (by omega) h' hnodup.2 hd' hw'
    have hnot:i∉L.toFinset:=by simpa using hnodup.1
    simpa [Finset.insert_union,Finset.union_insert,Finset.sum_insert hnot,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

#print axioms reserve_width_extend
#print axioms reserve_digit_refine
#print axioms reserve_width_family
end Erdos287
