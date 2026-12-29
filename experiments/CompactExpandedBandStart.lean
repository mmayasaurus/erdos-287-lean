import CompactExpandedBandMass
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem greedy_rat_subset (A:Finset ℕ) (w:ℕ→ℚ) (eps:ℚ)
    (hn:0≤eps) (hw:∀ d∈A,0≤w d∧w d≤eps):
    ∀ t:ℚ,0≤t → t≤∑ d∈A,w d →
      ∃ T⊆A, (∑ d∈T,w d)≤t ∧ t≤(∑ d∈T,w d)+eps := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro t ht hsum
    simp at hsum
    exact ⟨∅,by simp,by simpa using ht,by simp;linarith⟩
  | @insert a A ha ih =>
    intro t ht hsum
    rw [Finset.sum_insert ha] at hsum
    have hwa:=hw a (Finset.mem_insert_self _ _)
    have hwA:∀ d∈A,0≤w d∧w d≤eps:=fun d hd=>hw d (Finset.mem_insert_of_mem hd)
    by_cases h:t≤∑ d∈A,w d
    · obtain ⟨T,hT,h1,h2⟩:=ih hwA t ht h
      exact ⟨T,hT.trans (Finset.subset_insert _ _),h1,h2⟩
    · exact ⟨A,Finset.subset_insert _ _,by linarith,by linarith⟩

def mandatoryBand (A B:ℕ):Finset ℕ :=
  (Finset.Icc A B).filter (fun d=> ¬Even d ∨ d=A ∨ d=B)

theorem mandatory_gap (A B:ℕ) (h:A≤B) (S:Finset ℕ) (hS:mandatoryBand A B⊆S):
    compactGapSafe S A B := by
  refine ⟨hS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,h⟩,Or.inr (Or.inl rfl)⟩),
    hS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h,le_rfl⟩,Or.inr (Or.inr rfl)⟩),?_⟩
  intro i hi hj
  by_cases he:Even i
  · right
    apply hS
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr (by omega),Or.inl ?_⟩
    obtain ⟨k,hk⟩:=he
    intro hx
    obtain ⟨l,hl⟩:=hx
    omega
  · exact Or.inl (hS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hj.le⟩,Or.inl he⟩))

theorem bounded_start (B:ℕ) (e:ℕ→ℕ)
    (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B) (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)) (hB:1000≤B)
    (hm:bandMass (mandatoryBand ((B+4)/5) B)≤1)
    (hf:1≤bandMass ((Finset.Icc ((B+4)/5) B)\boundedPool e)):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧ bandMass S≤1 ∧
      1≤bandMass S+1/(((B+4)/5:ℕ):ℚ) ∧ ∀ d∈boundedPool e,d-1∈S∧d+1∈S := by
  let A:ℕ:=(B+4)/5
  let M:=mandatoryBand A B
  let P:=boundedPool e
  let C:=Finset.Icc A B\P
  have hA:0<A:=by dsimp [A];omega
  have hAB:A≤B:=by dsimp [A];omega
  have hMC:M⊆C:=by
    intro d hd
    have hh:=Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨hh.1,?_⟩
    intro hP
    have hg:=bounded_pool_geometry B e hlo hhi hB d hP
    rcases hh.2 with ho|he|he
    · exact ho hg.2.2
    · omega
    · omega
  let F:=C\M
  have hdis:Disjoint M F:=Finset.disjoint_left.mpr (fun d hd hf=>(Finset.mem_sdiff.mp hf).2 hd)
  have hu:M∪F=C:=Finset.union_sdiff_of_subset hMC
  have hsum:bandMass C=bandMass M+bandMass F:=by rw [←hu];unfold bandMass;rw [Finset.sum_union hdis]
  have hw:∀ d∈F,0≤(1:ℚ)/d∧(1:ℚ)/d≤1/A:=by
    intro d hd
    have hd':=Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1
    have ha:(0:ℚ)<A:=by exact_mod_cast hA
    have hb:(A:ℚ)≤d:=by exact_mod_cast hd'.1
    exact ⟨by positivity,one_div_le_one_div_of_le ha hb⟩
  obtain ⟨T,hT,h1,h2⟩:=greedy_rat_subset F (fun d=>(1:ℚ)/d) (1/A) (by positivity) hw (1-bandMass M)
    (by dsimp [M] at *;linarith) (by unfold bandMass at hsum;change 1≤bandMass C at hf;unfold bandMass at hf;unfold bandMass;linarith)
  let S:=M∪T
  have hMS:M⊆S:=Finset.subset_union_left
  have hSC:S⊆C:=Finset.union_subset hMC (hT.trans Finset.sdiff_subset)
  have hdisT:Disjoint M T:=hdis.mono_right hT
  have hmass:bandMass S=bandMass M+∑ d∈T,(1:ℚ)/d:=by unfold S bandMass;rw [Finset.sum_union hdisT]
  refine ⟨S,hSC.trans Finset.sdiff_subset,mandatory_gap A B hAB S hMS,?_,?_,?_⟩
  · rw [hmass];linarith
  · rw [hmass];linarith
  · intro d hd
    have hg:=bounded_pool_geometry B e hlo hhi hB d hd
    obtain ⟨k,hk⟩:=hg.2.2
    constructor <;> apply hMS <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_Icc.mpr (by omega),Or.inl ?_⟩
    · intro he
      obtain ⟨l,hl⟩:=he
      omega
    · intro he
      obtain ⟨l,hl⟩:=he
      omega

#print axioms bounded_start
end Erdos287.FreeLayerLift.Expanded
