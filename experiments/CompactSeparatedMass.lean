import InitializedSeparatedDigitRepair
open scoped BigOperators
namespace Erdos287

def compactMass (S:Finset ℕ):ℚ:=∑ d∈S,(1:ℚ)/d

/-- The protected repair changes the real target by at most its total
number of modified sites divided by the lower endpoint. -/
theorem compact_toggle_mass_budget (T A:Finset ℕ) (a K:ℕ) (ha:0<a)
    (hT:∀ d∈T,a≤d) (hc:T.card≤K):
    |compactMass (compactToggleSites A T)-compactMass A|≤(K:ℚ)/a := by
  classical
  have he:compactMass (compactToggleSites A T)-compactMass A=
      compactMass (T\A)-compactMass (T∩A):=by
    unfold compactMass
    rw [compact_toggle_sum_delta A T (fun d=>(1:ℚ)/d)]
    ring
  rw [he]
  have hmass:∀ S:Finset ℕ,(∀ d∈S,a≤d)→0≤compactMass S∧compactMass S≤(S.card:ℚ)/a:=by
    intro S hS
    unfold compactMass
    refine ⟨Finset.sum_nonneg (by intros;positivity),?_⟩
    calc
      _≤∑ _d∈S,(1:ℚ)/a:=Finset.sum_le_sum (fun d hd=>div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast ha) (by exact_mod_cast hS d hd))
      _=_:=by simp [div_eq_mul_inv]
  have hl:=hmass (T\A) (fun d hd=>hT d (Finset.mem_sdiff.mp hd).1)
  have hr:=hmass (T∩A) (fun d hd=>hT d (Finset.mem_inter.mp hd).1)
  have hcardL:(T\A).card≤K:=(Finset.card_le_card Finset.sdiff_subset).trans hc
  have hcardR:(T∩A).card≤K:=(Finset.card_le_card Finset.inter_subset_left).trans hc
  have hap:(0:ℚ)<a:=by exact_mod_cast ha
  have hL:=div_le_div_of_nonneg_right (by exact_mod_cast hcardL : ((T\A).card:ℚ)≤K) hap.le
  have hR:=div_le_div_of_nonneg_right (by exact_mod_cast hcardR : ((T∩A).card:ℚ)≤K) hap.le
  rw [abs_le]
  constructor <;> linarith

theorem initialized_separated_mass_repair (n a M:ℕ) (P:Fin n→Finset ℕ)
    (A:Finset ℕ) (w:ℕ→ℕ) (b q:Fin n→ℕ) (D:ℕ) (hD:0<D)
    (ha:0<a) (K:ℕ) (hK:(Finset.univ.biUnion P).card≤K)
    (hinit:D∣∑ d∈A,w d) (hpres:∀ i,∀ d∈P i,D∣w d)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hgeo:∀ i,∀ d∈P i,a<d∧d<M∧d-1∈A∧d+1∈A)
    (hsep:∀ d∈Finset.univ.biUnion P,d+1∉Finset.univ.biUnion P)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (hb:∀ i,0<b i) (hq:∀ i,0<q i)
    (htri:∀ i j,i<j→∀ d∈P j,(b i*q i)∣w d)
    (hlayer:∀ i,∀ d∈P i,b i∣w d)
    (hprior:∀ i:Fin n,∀ x:ℤ,(D:ℤ)∣x→(∀ j:Fin n,j < i →((b j*q j:ℕ):ℤ)∣x)→(b i:ℤ)∣x)
    (hfull:∀ i,∀ t:ZMod (q i),∃ S⊆P i,
      ∑ d∈S,(↑(w d/b i:ℕ):ZMod (q i))=t):
    ∃ T⊆Finset.univ.biUnion P,
      compactGapSafe (compactToggleSites A T) a M ∧
      |compactMass (compactToggleSites A T)-compactMass A|≤(K:ℚ)/a ∧
      D∣∑ d∈compactToggleSites A T,w d ∧
      ∀ i,(b i*q i)∣∑ d∈compactToggleSites A T,w d := by
  obtain ⟨T,hT,hg',hD',hrows⟩:=initialized_separated_digit_repair n a M P A w b q D hD
    hinit hpres hA hg hgeo hsep hdis hb hq htri hlayer hprior hfull
  refine ⟨T,hT,hg',?_,hD',hrows⟩
  apply compact_toggle_mass_budget T A a K ha ?_ ((Finset.card_le_card hT).trans hK)
  intro d hd
  obtain ⟨i,hi,hd'⟩:=Finset.mem_biUnion.mp (hT hd)
  exact (hgeo i d hd').1.le

#print axioms initialized_separated_mass_repair
#print axioms compact_toggle_mass_budget
end Erdos287
