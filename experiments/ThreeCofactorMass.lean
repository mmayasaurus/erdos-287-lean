import ThreeCofactorForbidden
import OmissionMass
import AnchorMaximalEventually
open scoped BigOperators
namespace Erdos287
/-- The three-cofactor forbidden families are pairwise disjoint.
This converts prime-count lower estimates into an exact mass deficit. -/
theorem three_cofactor_tail_mass (a M:ℕ) (ys:List ℕ)
    (hx:Counterexample (a::ys)) (hm:(a::ys).getLast (by simp)=M)
    (hM:48≤M) (P Q R:Finset ℕ)
    (hP:∀ p∈P,p.Prime∧M<2*p∧p≤M)
    (hQ:∀ p∈Q,p.Prime∧M<4*p∧2*p≤M)
    (hR:∀ p∈R,p.Prime∧M<4*p∧3*p≤M) :
    1+(∑ p∈P,(1:ℚ)/p)+(∑ p∈Q,(1:ℚ)/(2*p:ℕ))+
      (∑ p∈R,(1:ℚ)/(3*p:ℕ))≤∑ d∈Finset.Icc a M,(1:ℚ)/d := by
  classical
  let xs:=a::ys
  have hg:=hx.2.2.1
  have hmin:∀ d∈xs,a≤d:=by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hd).le
  have hlast:(a::ys)[ys.length]'(by simp)=M:=by
    have hh:=List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax:∀ d∈xs,d≤M:=by
    intro d hd
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hd
    have hh:=gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hspan:=counterexample_endpoint_bounds a M ys hx hm
  let Q':=Q.image (fun p=>2*p)
  let R':=R.image (fun p=>3*p)
  let F:=P∪Q'∪R'
  have hP':∀ p∈P,11<p∧p%2=1∧p%3≠0:=by
    intro p hp
    obtain ⟨hp',h1,h2⟩:=hP p hp
    have hodd:=Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega))
    have h3:¬3∣p:=by
      intro hd
      rcases (Nat.dvd_prime hp').mp hd with h|h <;> omega
    exact ⟨by omega,hodd,by simpa [Nat.dvd_iff_mod_eq_zero] using h3⟩
  have hQ':∀ p∈Q,11<p∧p%2=1∧p%3≠0:=by
    intro p hp
    obtain ⟨hp',h1,h2⟩:=hQ p hp
    have hodd:=Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega))
    have h3:¬3∣p:=by
      intro hd
      rcases (Nat.dvd_prime hp').mp hd with h|h <;> omega
    exact ⟨by omega,hodd,by simpa [Nat.dvd_iff_mod_eq_zero] using h3⟩
  have hR':∀ p∈R,11<p∧p%2=1∧p%3≠0:=by
    intro p hp
    obtain ⟨hp',h1,h2⟩:=hR p hp
    have hodd:=Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega))
    have h3:¬3∣p:=by
      intro hd
      rcases (Nat.dvd_prime hp').mp hd with h|h <;> omega
    exact ⟨by omega,hodd,by simpa [Nat.dvd_iff_mod_eq_zero] using h3⟩
  have hdisPQ:Disjoint P Q':=by
    apply Finset.disjoint_left.mpr
    intro d hd hq
    obtain ⟨q,hqmem,rfl⟩:=Finset.mem_image.mp hq
    have :=(hP' _ hd).2.1
    omega
  have hdisPR:Disjoint P R':=by
    apply Finset.disjoint_left.mpr
    intro d hd hq
    obtain ⟨q,hqmem,rfl⟩:=Finset.mem_image.mp hq
    have :=(hP' _ hd).2.2
    omega
  have hdisQR:Disjoint Q' R':=by
    apply Finset.disjoint_left.mpr
    intro d hd hr
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hr
    have :=(hR' _ hr).2.1
    omega
  have hsub:F⊆Finset.Icc a M:=by
    intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · rcases Finset.mem_union.mp hd with hp|hq
      · have :=hP d hp
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · obtain ⟨q,hqmem,rfl⟩:=Finset.mem_image.mp hq
        have :=hQ q hqmem
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hd
      have :=hR r hr
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hno:Disjoint xs.toFinset F:=by
    apply Finset.disjoint_left.mpr
    intro d hd hf
    have hd':d∈xs:=by simpa using hd
    rcases Finset.mem_union.mp hf with hf|hf
    · rcases Finset.mem_union.mp hf with hp|hq
      · obtain ⟨hpr,h1,h2⟩:=hP d hp
        exact (three_cofactor_forbidden xs M d hx hmax hpr (by omega) (hP' d hp).1).1 hd'
      · obtain ⟨q,hqmem,rfl⟩:=Finset.mem_image.mp hq
        obtain ⟨hpr,h1,h2⟩:=hQ q hqmem
        exact (three_cofactor_forbidden xs M q hx hmax hpr h1 (hQ' q hqmem).1).2.1 hd'
    · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hf
      obtain ⟨hpr,h1,h2⟩:=hR r hr
      exact (three_cofactor_forbidden xs M r hx hmax hpr h1 (hR' r hr).1).2.2 hd'
  have hsum:(∑ d∈xs.toFinset,(1:ℚ)/d)=1:=by
    rw [List.sum_toFinset _ (smallGaps_nodup _ hg)]
    exact (unitSum_one_iff _ (fun d hd=>by have:=hx.2.1 d hd;omega)).mpr hx.2.2.2
  have H:=forced_omission_mass xs.toFinset (Finset.Icc a M) F
    (fun d hd=>Finset.mem_Icc.mpr ⟨hmin d (by simpa using hd),hmax d (by simpa using hd)⟩) hsub hno hsum
  have hdis:Disjoint (P∪Q') R':=Finset.disjoint_union_left.mpr ⟨hdisPR,hdisQR⟩
  unfold F at H
  rw [Finset.sum_union hdis,Finset.sum_union hdisPQ] at H
  unfold Q' R' at H
  rw [Finset.sum_image (fun x _ y _ hh=>by omega),Finset.sum_image (fun x _ y _ hh=>by omega)] at H
  linarith
#print axioms three_cofactor_tail_mass
end Erdos287

