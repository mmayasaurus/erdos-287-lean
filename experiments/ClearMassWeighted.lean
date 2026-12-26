import ClearMassCover
open scoped BigOperators
namespace Erdos287

/-- The weight of a union is at most the sum of its parts, for
    nonnegative weights. -/
theorem clear_sum_union_le (A B : Finset ℕ) (w : ℕ→ℚ)
    (hw:∀ n,0≤w n) :
    ∑ n∈A∪B,w n≤(∑ n∈A,w n)+(∑ n∈B,w n) := by
  classical
  have h := Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=w)
  have hn : 0≤∑ n∈A∩B,w n := Finset.sum_nonneg (fun n _=>hw n)
  linarith

/-- Exact charge of an interior selected site to an omitted
    predecessor or successor, with clear sites and endpoints separate. -/
theorem selected_weight_clear_cover (S : Finset ℕ) (a b : ℕ)
    (hS:S⊆Finset.Icc a b) (w : ℕ→ℚ) (hw:∀ n,0≤w n) :
    ∑ n∈S,w n≤
      (∑ n∈clearSites S a b,w n)+w a+w b+
      (∑ n∈(Finset.Icc a b\S).image (fun n=>n+1),w n)+
      (∑ n∈(Finset.Icc a b\S).image (fun n=>n-1),w n) := by
  classical
  let H := Finset.Icc a b\S
  let C := clearSites S a b
  let E : Finset ℕ := {a,b}
  let L := H.image (fun n=>n+1)
  let R := H.image (fun n=>n-1)
  have hs : S⊆(C∪E)∪(L∪R) := selected_clear_cover S a b hS
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _=>hw n : ∀ n∈(C∪E)∪(L∪R),n∉S→0≤w n)
  have h₂ := clear_sum_union_le (C∪E) (L∪R) w hw
  have h₃ := clear_sum_union_le C E w hw
  have h₄ := clear_sum_union_le L R w hw
  have h₅ : ∑ n∈E,w n≤w a+w b := by
    have he := clear_sum_union_le {a} {b} w hw
    simpa [E,Finset.singleton_union] using he
  change ∑ n∈S,w n≤(∑ n∈C,w n)+w a+w b+(∑ n∈L,w n)+(∑ n∈R,w n)
  linarith

/-- With a Lipschitz reciprocal weight, the charge costs at most
    twice total omitted mass plus two shifts per omitted site. -/
theorem selected_weight_two_thirds (S : Finset ℕ) (a b : ℕ)
    (hS:S⊆Finset.Icc a b) (ha:1≤a)
    (w : ℕ→ℚ) (hw:∀ n,0≤w n) (ε : ℚ)
    (hshift : ∀ n∈Finset.Icc a b,w (n+1)≤w n+ε ∧ w (n-1)≤w n+ε) :
    3*(∑ n∈S,w n)≤2*(∑ n∈Finset.Icc a b,w n)+
      (∑ n∈clearSites S a b,w n)+w a+w b+2*ε*(Finset.Icc a b\S).card := by
  classical
  let H := Finset.Icc a b\S
  have hpos (n : ℕ) (hn:n∈H) : 1≤n :=
    ha.trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
  have hL : ∑ n∈H.image (fun n=>n+1),w n ≤ (∑ n∈H,w n)+ε*H.card := by
    rw [Finset.sum_image (by intro x _ y _ h; change x+1=y+1 at h; omega)]
    have h := Finset.sum_le_sum (s:=H) (fun n hn=>(hshift n (Finset.mem_sdiff.mp hn).1).1)
    rw [Finset.sum_add_distrib] at h
    simpa [mul_comm] using h
  have hR : ∑ n∈H.image (fun n=>n-1),w n ≤ (∑ n∈H,w n)+ε*H.card := by
    rw [Finset.sum_image (by intro x hx y hy h; have hx':=hpos x hx; have hy':=hpos y hy; change x-1=y-1 at h;omega)]
    have h := Finset.sum_le_sum (s:=H) (fun n hn=>(hshift n (Finset.mem_sdiff.mp hn).1).2)
    rw [Finset.sum_add_distrib] at h
    simpa [mul_comm] using h
  have hcover := selected_weight_clear_cover S a b hS w hw
  have hsplit := Finset.sum_sdiff (f:=w) hS
  change (∑ n∈H,w n)+(∑ n∈S,w n)=∑ n∈Finset.Icc a b,w n at hsplit
  change 3*(∑ n∈S,w n)≤2*(∑ n∈Finset.Icc a b,w n)+
      (∑ n∈clearSites S a b,w n)+w a+w b+2*ε*H.card
  nlinarith

#print axioms clear_sum_union_le
#print axioms selected_weight_clear_cover
#print axioms selected_weight_two_thirds
end Erdos287
