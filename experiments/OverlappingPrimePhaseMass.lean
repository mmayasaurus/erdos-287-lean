import OverlappingPrimePhase
import DefectMass
open scoped BigOperators
namespace Erdos287
/-- Direct connection of overlapping prime windows to the mass target:
the full reciprocal baseline must lose a quantitative amount. -/
theorem overlapping_prime_phase_mass (a M h:ℕ) (ys:List ℕ)
    (hx:Counterexample (a::ys)) (hm:(a::ys).getLast (by simp)=M)
    (hM:48≤M) (T E1 E2:Finset ℕ)
    (hT:∀ t∈T,M<4*t ∧ 2*t+2*h+1≤M ∧ a<2*t)
    (P Q:ℕ→Prop) [DecidablePred P] [DecidablePred Q]
    (hp:∀ t∈T,¬P t→t∈E1) (hq:∀ t∈T,¬Q t→2*t+1∈E2)
    (hP:∀ t∈T,P t→∃ q,q.Prime∧t≤q∧q≤t+h)
    (hQ:∀ t∈T,Q t→∃ p,p.Prime∧2*t+1≤p∧p≤2*t+1+2*h) :
    (∑ i∈Finset.Ico a M,(1:ℚ)/(i+1))+
      ((T.card:ℚ)-(E1.card:ℚ)-(E2.card:ℚ))/((h+1:ℕ)*M:ℕ)≤2 := by
  classical
  let xs:=a::ys
  have hg:=hx.2.2.1
  have hmin : ∀ d∈xs,a≤d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hd).le
  have hlast : (a::ys)[ys.length]'(by simp)=M := by
    have hh:=List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d∈xs,d≤M := by
    intro d hd
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hd
    have hh:=gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hmem:M∈xs:=hm ▸ List.getLast_mem (by simp [xs])
  have hhT:∀ t∈T,M<4*t ∧ 2*t+2*h+1≤M ∧
    (∃ a∈xs,a<2*t) ∧ (∃ b∈xs,2*t+2*h+1≤b):=by
      intro t ht
      obtain ⟨h1,h2,h3⟩:=hT t ht
      exact ⟨h1,h2,⟨a,by simp [xs],h3⟩,⟨M,hmem,h2⟩⟩
  have hB:=overlapping_prime_phase_budget xs M h hx hmax hM T E1 E2 hhT P Q hp hq hP hQ
  let U:=Finset.Ico a M
  have hpos:0<a:=by have := hx.2.1 a (by simp);omega
  have hgap : ∀ i∈U,i∈xs.toFinset ∨ i+1∈xs.toFinset := by
    intro i hi
    obtain ⟨hi1,hi2⟩:=Finset.mem_Ico.mp hi
    by_cases h1:i=a
    · left; simp [xs,h1]
    by_cases h2:i+1=M
    · right; simpa [h2] using hmem
    simpa using gap_two_internal_hit xs i hg ⟨a,by simp [xs],by omega⟩ ⟨M,hmem,by omega⟩
  let V:=U.filter (fun i=>i∈xs.toFinset ∧ i+1∈xs.toFinset)
  have hS:oneGaps xs.toFinset 0 M⊆V.image (fun i=>i+1):=by
    intro i hi
    obtain ⟨hi,hs,ht⟩:=Finset.mem_filter.mp hi
    obtain ⟨hi1,hi2⟩:=Finset.mem_Icc.mp hi
    have hlow:=hmin (i-1) (by simpa using ht)
    apply Finset.mem_image.mpr
    refine ⟨i-1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlow,by omega⟩,ht,?_⟩,by omega⟩
    simpa [show i-1+1=i by omega] using hs
  have hc:=Finset.card_le_card hS
  rw [Finset.card_image_of_injective _ (fun i j h=>by omega)] at hc
  have hB':T.card≤V.card*(h+1)+E1.card+E2.card:=by
    have hh:=Nat.mul_le_mul_right (h+1) hc
    omega
  have hsum:(∑ d∈xs.toFinset,(1:ℚ)/d)=1:=by
    rw [List.sum_toFinset _ (smallGaps_nodup _ hg)]
    exact (unitSum_one_iff _ (fun d hd=>by have:=hx.2.1 d hd;omega)).mpr hx.2.2.2
  have hm' := defect_mass_one xs.toFinset U M (by omega)
    (fun i hi=>by have hh:=Finset.mem_Ico.mp hi;omega) hgap hsum
  change (∑ i∈U,(1:ℚ)/(i+1))+(V.card:ℚ)/M≤2 at hm'
  have hq':(T.card:ℚ)≤(V.card:ℚ)*((h:ℚ)+1)+E1.card+E2.card:=by exact_mod_cast hB'
  have hMq:(0:ℚ)<M:=by exact_mod_cast (show 0<M by omega)
  have hhq:0<(h:ℚ)+1:=by positivity
  push_cast
  have hfinal:((T.card:ℚ)-E1.card-E2.card)/(((h:ℚ)+1)*M)≤(V.card:ℚ)/M:=by
    apply (div_le_div_iff₀ (mul_pos hhq hMq) hMq).mpr
    nlinarith [mul_le_mul_of_nonneg_right hq' hMq.le]
  linarith
#print axioms overlapping_prime_phase_mass
end Erdos287

