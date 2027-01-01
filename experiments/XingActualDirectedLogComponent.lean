import XingEqualMassLogRow
import XingDirectedClosedRowComponent
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A closed component of pairwise coprime prime-power rows above
the square-root barrier cannot occur in a minimum-support repair
on a grid missing their top digits. Membership in each actual row
is derived from divisibility, not assumed. -/
theorem xing_actual_directed_log_component (A B U I:Finset ℕ) (a M K:ℕ)
    (p e H:ℕ→ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M) (hAU:A⊆U) (hBU:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hp:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧0<H i∧7*(H i:ℝ)<Real.log (p i:ℝ))
    (hd:∀ i∈I,∀ j∈I,i≠j→(p i^e i).Coprime (p j^e j)∧M<(p i^e i)*(p j^e j))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hcontact:∀ i : ℕ, a ≤ i → i < M →
      (i∈I.biUnion (fun j=>U.filter fun n=>p j^e j∣n)∧i+1∉I.biUnion (fun j=>U.filter fun n=>p j^e j∣n)→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉I.biUnion (fun j=>U.filter fun n=>p j^e j∣n)∧i+1∈I.biUnion (fun j=>U.filter fun n=>p j^e j∣n)→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B)))
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card):
    ∀ i∈I,∀ n∈U,p i^e i∣n→(n∈A↔n∈B) := by
  let R:=fun j=>U.filter fun n=>p j^e j∣n
  have hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j):=by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨hc,hmul⟩:=hd i hi j hj hij
    have h1:=Finset.mem_filter.mp hn
    have h2:=Finset.mem_filter.mp hm
    have hdiv: (p i^e i)*(p j^e j)∣n:=hc.mul_dvd_of_dvd_of_dvd h1.2 h2.2
    exact (not_le_of_gt hmul) ((Nat.le_of_dvd (hU n h1.1).1 hdiv).trans (hU n h1.1).2)
  have heq:∀ i∈I,(∑ n∈A∩R i,(1:ℚ)/n)=∑ n∈B∩R i,(1:ℚ)/n:=by
    intro i hi
    obtain ⟨hpr,he,hk,hh,h0,hs⟩:=hp i hi
    exact xing_equal_mass_log_row A B U M K (p i) (e i) (H i) hpr he hAU hBU hU hk hh h0 hs hgrid
  intro i hi n hn hdiv
  exact xing_directed_closed_row_component A B a M I R hA hB (fun n hn=>hU n (hAU hn)) (fun n hn=>hU n (hBU hn)) hdis heq hcontact hmin i hi n (Finset.mem_filter.mpr ⟨hn,hdiv⟩)
#print axioms xing_actual_directed_log_component
end
end Erdos287
