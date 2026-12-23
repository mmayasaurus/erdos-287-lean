module
public import EntropyRows
public import Mathlib.Algebra.GCDMonoid.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators

def menu (K : Nat) : Finset Nat := (Finset.range (K+1)).erase 0

def primeRows (K : Nat) (ps : List Nat) : List (Finset Nat) :=
  ps.map (fun p=>(menu (K/p)).image (p*·))

def smoothMenu (K : Nat) (ps : List Nat) : Finset Nat :=
  (menu K).filter (fun j => ∀ p∈ps,¬p∣j)

theorem mem_menu {K j : Nat} : j∈menu K ↔ 0<j ∧ j≤K := by
  simp [menu,Finset.mem_range]

theorem row_partition (K : Nat) (ps : List Nat) (hp : ∀ p∈ps, 0<p) :
    menu K = smoothMenu K ps ∪ (primeRows K ps).foldr (·∪·) ∅ := by
  classical
  have aux : ∀ (l : List (Finset Nat)) j, j∈l.foldr (·∪·) ∅ ↔ ∃ s∈l, j∈s := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih => intro j; simp [ih]
  ext j
  constructor
  · intro hj
    by_cases h : ∀ p∈ps,¬p∣j
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj,h⟩))
    · push Not at h
      obtain ⟨p,hp',hd⟩ := h
      obtain ⟨k,rfl⟩ := hd
      have hp0 := hp p hp'
      have hm := mem_menu.mp hj
      have hkm : k∈menu (K/p) := mem_menu.mpr ⟨by
        by_contra! hz
        have hk0 : k=0 := by omega
        simp [hk0] at hm, (Nat.le_div_iff_mul_le hp0).2 (by simpa [Nat.mul_comm] using hm.2)⟩
      exact Finset.mem_union.mpr (Or.inr ((aux _ _).2 ⟨_,List.mem_map.mpr ⟨p,hp',rfl⟩,Finset.mem_image.mpr ⟨k,hkm,rfl⟩⟩))
  · intro hj
    rcases Finset.mem_union.mp hj with h|h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨s,hs,hj⟩ := (aux _ _).1 h
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hs
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have hk' := mem_menu.mp hk
      exact mem_menu.mpr ⟨Nat.mul_pos (hp p hp') hk'.1,by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (hp p hp')).1 hk'.2⟩

/-- Universal finite row decomposition. Each row and the smooth part can
    use its own common denominator; no assumptions on disjointness needed
    for an upper bound on possible sums. -/
theorem row_partition_entropy (K A S : Nat) (ps : List Nat) (D : Nat→Nat)
    (hp : ∀ p∈ps,0<p)
    (hs : S∣A) (hsd : ∀ j∈smoothMenu K ps,j∣S)
    (hd : ∀ p∈ps,p*D p∣A)
    (hmenu : ∀ p∈ps,∀ j∈menu (K/p),j∣D p) :
    (possibleSums (menu K) (fun j=>A/j)).card ≤
      ((∑ j∈smoothMenu K ps,S/j)+1) *
        (ps.map (fun p=>(possibleSums (menu (K/p)) (fun j=>D p/j)).card)).prod := by
  obtain ⟨C,hA⟩ := hs
  rw [row_partition K ps hp]
  have hscale : ∀ j∈smoothMenu K ps,A/j=C*(S/j) := by
    intro j hj
    have hj0 := (mem_menu.mp (Finset.mem_filter.mp hj).1).1
    obtain ⟨k,hk⟩ := hsd j hj
    rw [hA,hk]
    have he : j*k*C=j*(C*k) := by ring
    rw [he,Nat.mul_div_cancel_left _ hj0,Nat.mul_div_cancel_left _ hj0]
  refine (split_grid_entropy_bound (smoothMenu K ps) (primeRows K ps) (fun j=>A/j) (fun j=>S/j) C hscale).trans ?_
  apply Nat.mul_le_mul_left
  unfold primeRows
  rw [List.map_map]
  clear hsd hscale
  induction ps with
  | nil => simp
  | cons p qs ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_def]
    apply Nat.mul_le_mul
    · obtain ⟨c,hc⟩ := hd p (List.mem_cons_self)
      exact row_denominator_scaling _ p A (D p) c (hp p List.mem_cons_self) hc
        (fun j hj=>⟨(mem_menu.mp hj).1,hmenu p List.mem_cons_self j hj⟩)
    · exact ih (fun p h=>hp p (List.mem_cons_of_mem _ h))
        (fun p h=>hd p (List.mem_cons_of_mem _ h))
        (fun p h=>hmenu p (List.mem_cons_of_mem _ h))


def menuLCM (K : Nat) := (menu K).lcm id

def harmonicCount (K : Nat) :=
    (possibleSums (menu K) (fun j=>menuLCM K/j)).card

/-- The unconditional recursion underlying the classical entropy estimate
    for Erdős #320, in integer-cleared form, for use in #287. -/
theorem harmonic_entropy_recursion (K : Nat) (ps : List Nat)
    (hp : ∀ p∈ps,0<p ∧ p≤K) :
    harmonicCount K ≤
      ((∑ j∈smoothMenu K ps,(smoothMenu K ps).lcm id/j)+1) *
      (ps.map (fun p=>harmonicCount (K/p))).prod := by
  unfold harmonicCount
  apply row_partition_entropy K (menuLCM K) ((smoothMenu K ps).lcm id)
      ps (fun p=>menuLCM (K/p)) (fun p h=>(hp p h).1)
  · exact Finset.lcm_mono (Finset.filter_subset _ _)
  · intro j hj
    exact Finset.dvd_lcm (f:=id) hj
  · intro p hp'
    unfold menuLCM
    have ha : (menu (K/p)).lcm id ∣ menuLCM K / p := by
      apply Finset.lcm_dvd
      intro j hj
      have h := mem_menu.mp hj
      have hmem : p*j∈menu K := mem_menu.mpr
        ⟨Nat.mul_pos (hp p hp').1 h.1,by simpa [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le (hp p hp').1).1 h.2⟩
      have hd : p*j∣menuLCM K := Finset.dvd_lcm (f:=id) hmem
      obtain ⟨k,hk⟩ := hd
      rw [hk]
      have he : p*j*k=p*(j*k) := by ring
      rw [he,Nat.mul_div_cancel_left _ (hp p hp').1]
      exact dvd_mul_right j k
    have hpA : p∣menuLCM K := Finset.dvd_lcm (f:=id) (mem_menu.mpr (hp p hp'))
    have hmul : p*(menuLCM K/p)=menuLCM K := Nat.mul_div_cancel' hpA
    have hdiv := Nat.mul_dvd_mul_left p ha
    rw [hmul] at hdiv
    exact hdiv
  · intro p hp' j hj
    exact Finset.dvd_lcm (f:=id) hj

#print axioms harmonic_entropy_recursion
#print axioms row_partition
#print axioms row_partition_entropy
end Erdos287
