import XingGroupedTerminalMass
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Since equal-mass rows contribute zero net change, exterior
additions must supply the prescribed grid correction and pay for
the terminal groups' exterior removals. -/
theorem xing_external_mass_budget_gap (A B R:Finset ℕ) (G:Finset ℕ) (M:ℕ)
    (hM:0<M) (hAb:∀ n∈A,0<n∧n≤M)
    (hrows:(∑ n∈A∩R,(1:ℚ)/n)=∑ n∈B∩R,(1:ℚ)/n)
    (hcount:G.card≤2*((A\B)\R).card):
    (∑ n∈B,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)+(G.card:ℚ)/(2*(M:ℚ))
      ≤ ∑ n∈(B\A)\R,(1:ℚ)/n := by
  let E:=(A\B)\R
  let F:=(B\A)\R
  have hmass:=xing_component_external_mass G E M hM
    (fun n hn=>hAb n (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1) hcount
  have ha:(A\R)∪(A∩R)=A:=by ext n;simp
  have hb:(B\R)∪(B∩R)=B:=by ext n;simp
  have hda:Disjoint (A\R) (A∩R):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hm).2)
  have hdb:Disjoint (B\R) (B∩R):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hm).2)
  have he:(A\R)\(B\R)=E:=by ext n;simp [E];tauto
  have hf:(B\R)\(A\R)=F:=by ext n;simp [F];tauto
  have hdiff:=xing_signed_symmdiff_mass (B\R) (A\R)
  rw [hf,he] at hdiff
  have hdis:Disjoint F E:=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).1)
  have hF:∑ n∈F,(if decide (n∈B\R) then (1:ℚ)/n else -(1:ℚ)/n)=∑ n∈F,(1:ℚ)/n:=by
    apply Finset.sum_congr rfl
    intro n hn
    simp [show n∈B\R from Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1,(Finset.mem_sdiff.mp hn).2⟩]
  have hE:∑ n∈E,(if decide (n∈B\R) then (1:ℚ)/n else -(1:ℚ)/n)=-(∑ n∈E,(1:ℚ)/n):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp [show n∉B\R from fun hh=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).2 (Finset.mem_sdiff.mp hh).1,neg_div]
  unfold xingSignedGridMass at hdiff
  rw [Finset.sum_union hdis,hF,hE] at hdiff
  have ha':(∑ n∈A,(1:ℚ)/n)=(∑ n∈A\R,(1:ℚ)/n)+(∑ n∈A∩R,(1:ℚ)/n):=by nth_rw 1 [←ha];rw [Finset.sum_union hda]
  have hb':(∑ n∈B,(1:ℚ)/n)=(∑ n∈B\R,(1:ℚ)/n)+(∑ n∈B∩R,(1:ℚ)/n):=by nth_rw 1 [←hb];rw [Finset.sum_union hdb]
  change _≤∑ n∈F,(1:ℚ)/n
  linarith
#print axioms xing_external_mass_budget_gap
end
end Erdos287
