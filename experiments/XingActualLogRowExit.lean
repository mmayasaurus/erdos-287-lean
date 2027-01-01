import XingEqualMassLogRow
import XingDirectedReachability
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A closed component of pairwise coprime prime-power rows above
the square-root barrier cannot occur in a minimum-support repair
on a grid missing their top digits. Membership in each actual row
is derived from divisibility, not assumed. -/
theorem xing_actual_log_row_exit (A B U I:Finset ℕ) (a M K:ℕ)
    (p e H:ℕ→ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M) (hAU:A⊆U) (hBU:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hp:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧0<H i∧7*(H i:ℝ)<Real.log (p i:ℝ))
    (hd:∀ i∈I,∀ j∈I,i≠j→(p i^e i).Coprime (p j^e j)∧M<(p i^e i)*(p j^e j))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (r:ℕ) (hr:r∈I) (hchange:∃ n∈U,p r^e r∣n∧¬(n∈A↔n∈B)):
    ∃ j∈I,Relation.ReflTransGen
      (xingRowArrow A B (fun j=>U.filter fun n=>p j^e j∣n)) r j ∧
      ∃ x∈U,p j^e j∣x∧∃ y, (∀ k∈I, y∉U∨¬p k^e k∣y) ∧
      x∉A∧x∈B∧y∈A∧y∉B∧(x+1=y∨y+1=x) := by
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
  have hc:∃ n∈R r,¬(n∈A↔n∈B):=by
    obtain ⟨n,hn,hd,hne⟩:=hchange
    exact ⟨n,Finset.mem_filter.mpr ⟨hn,hd⟩,hne⟩
  obtain ⟨j,hj,hreach,x,hx,y,hy,hxa,hxb,hya,hyb,hadj⟩:=
    xing_directed_exit A B a M I R r hr hA hB (fun n hn=>hU n (hAU hn))
      (fun n hn=>hU n (hBU hn)) hdis heq hmin hc
  have hx':x∈U∧p j^e j∣x:=Finset.mem_filter.mp hx
  refine ⟨j,hj,hreach,x,hx'.1,hx'.2,y,?_,hxa,hxb,hya,hyb,hadj⟩
  intro k hk
  by_cases hyU:y∈U
  · right
    intro hdiv
    exact hy (Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hyU,hdiv⟩⟩)
  · exact Or.inl hyU
#print axioms xing_actual_log_row_exit
end
end Erdos287
