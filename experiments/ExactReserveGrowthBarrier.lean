import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A reserve of h Boolean sites has at most 2^h different
attainable numerator values. This is necessary even for perfectly
chosen sites and no blocked components. -/
theorem reserve_interval_entropy (C:Finset ℕ) (w:ℕ→ℕ) (a b:ℕ) (hab:a≤b)
    (h:∀ n,a≤n→n≤b→∃ S⊆C,∑ i∈S,w i=n) :
    b-a+1≤2^C.card := by
  classical
  let V:=C.powerset.image (fun S=>∑ i∈S,w i)
  have hsub:Finset.Icc a b⊆V := by
    intro n hn
    obtain ⟨S,hS,hs⟩:=h n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    exact Finset.mem_image.mpr ⟨S,Finset.mem_powerset.mpr hS,hs⟩
  have hc:=Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hV:V.card≤C.powerset.card:=Finset.card_image_le
  rw [Finset.card_powerset] at hV
  omega

/-- If the target grid is refined by p, the minimum total pool size
must grow with the number of digits in the resulting interval.
Compressing witnesses cannot bypass this counting obstruction. -/
theorem reserve_refinement_entropy (C:Finset ℕ) (w:ℕ→ℕ) (a b p H:ℕ)
    (hab:p*a+H≤p*b)
    (h:∀ n,p*a+H≤n→n≤p*b→∃ S⊆C,∑ i∈S,w i=n) :
    p*(b-a)-H+1≤2^C.card := by
  have hh:=reserve_interval_entropy C w (p*a+H) (p*b) hab h
  have he:p*(b-a)=p*b-p*a:=Nat.mul_sub_left_distrib _ _ _
  omega
#print axioms reserve_interval_entropy
#print axioms reserve_refinement_entropy
end Erdos287
