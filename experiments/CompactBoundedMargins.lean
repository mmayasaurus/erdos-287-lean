import CompactBoundedNearOne
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem odd_band_upper (u v:ℕ) (hu:0<u) (huv:u≤v) :
    (∑ k∈Finset.Ico u v,(1:ℚ)/(2*k+1:ℕ)) ≤ (v-u:ℕ)/(2*(u:ℚ)) := by
  have huq:(0:ℚ)<u:=by exact_mod_cast hu
  calc
    _ ≤ ∑ _k∈Finset.Ico u v,(1:ℚ)/(2*(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h:= (Finset.mem_Ico.mp hk).1
      have hh:(u:ℚ)≤k:=by exact_mod_cast h
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = _ := by simp [Nat.card_Ico,div_eq_mul_inv]

theorem mandatory_quarter_mass (a:ℕ) (ha:0<a) :
    bandMass (mandatoryBand (4*a) (20*a)) ≤ 23/24 + 2/(4*(a:ℚ)) := by
  let O:Finset ℕ := (Finset.Ico (2*a) (10*a)).image (fun k=>2*k+1)
  have hsub:mandatoryBand (4*a) (20*a)⊆ O∪{4*a,20*a}:=by
    intro d hd
    obtain ⟨hd',he⟩:=Finset.mem_filter.mp hd
    obtain ⟨hl,hh⟩:=Finset.mem_Icc.mp hd'
    apply Finset.mem_union.mpr
    rcases he with ho|h|h
    · left
      apply Finset.mem_image.mpr
      have hodd:d%2=1:=by
        by_contra! hz
        apply ho
        exact ⟨d/2,by omega⟩
      exact ⟨d/2,Finset.mem_Ico.mpr (by omega),by omega⟩
    · right; simp [h]
    · right; simp [h]
  have hdis:Disjoint O ({4*a,20*a}:Finset ℕ):=by
    rw [Finset.disjoint_left]
    intro d hd he
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    simp at he
    omega
  have ho:bandMass O ≤ 23/24 := by
    unfold bandMass O
    rw [Finset.sum_image (fun x hx y hy h=>by omega)]
    have h1:=odd_band_upper (2*a) (3*a) (by omega) (by omega)
    have h2:=odd_band_upper (3*a) (4*a) (by omega) (by omega)
    have h3:=odd_band_upper (4*a) (6*a) (by omega) (by omega)
    have h4:=odd_band_upper (6*a) (8*a) (by omega) (by omega)
    have h5:=odd_band_upper (8*a) (10*a) (by omega) (by omega)
    have haQ:(0:ℚ)<a:=by exact_mod_cast ha
    have e1 : 3*a-2*a=a:=by omega
    have e2 : 4*a-3*a=a:=by omega
    have e3 : 6*a-4*a=2*a:=by omega
    have e4 : 8*a-6*a=2*a:=by omega
    have e5 : 10*a-8*a=2*a:=by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    rw [e4] at h4
    rw [e5] at h5
    push_cast at h1 h2 h3 h4 h5
    have t1 : (a:ℚ)/(2*(2*a))=1/4:=by field_simp <;> ring
    have t2 : (a:ℚ)/(2*(3*a))=1/6:=by field_simp <;> ring
    have t3 : (2*(a:ℚ))/(2*(4*a))=1/4:=by field_simp <;> ring
    have t4 : (2*(a:ℚ))/(2*(6*a))=1/6:=by field_simp <;> ring
    have t5 : (2*(a:ℚ))/(2*(8*a))=1/8:=by field_simp <;> ring
    rw [t1] at h1
    rw [t2] at h2
    rw [t3] at h3
    rw [t4] at h4
    rw [t5] at h5
    have h12:=Finset.sum_Ico_consecutive (fun k:ℕ=>(1:ℚ)/(2*k+1:ℕ)) (show 2*a≤3*a by omega) (show 3*a≤4*a by omega)
    have h123:=Finset.sum_Ico_consecutive (fun k:ℕ=>(1:ℚ)/(2*k+1:ℕ)) (show 2*a≤4*a by omega) (show 4*a≤6*a by omega)
    have h1234:=Finset.sum_Ico_consecutive (fun k:ℕ=>(1:ℚ)/(2*k+1:ℕ)) (show 2*a≤6*a by omega) (show 6*a≤8*a by omega)
    have h12345:=Finset.sum_Ico_consecutive (fun k:ℕ=>(1:ℚ)/(2*k+1:ℕ)) (show 2*a≤8*a by omega) (show 8*a≤10*a by omega)
    push_cast at h12 h123 h1234 h12345 ⊢
    linarith
  have hh:=bandMass_mono hsub
  have he:bandMass (O∪{4*a,20*a})=bandMass O+bandMass {4*a,20*a}:=by unfold bandMass;rw [Finset.sum_union hdis]
  have hcard:=bandMass_le_card ({4*a,20*a}:Finset ℕ) (4*a) (by omega) (by intro d hd;simp at hd;omega)
  have hc:({4*a,20*a}:Finset ℕ).card≤2:=by exact (Finset.card_insert_le _ _).trans (by simp)
  have he2:bandMass {4*a,20*a}≤2/(4*(a:ℚ)):=by
    apply hcard.trans
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  linarith

theorem full_band_lower (u v:ℕ) (hu:0<u) (huv:u≤v):
    ((v-u:ℕ):ℚ)/v ≤ ∑ d∈Finset.Ico u v,(1:ℚ)/d := by
  calc
    _ = ∑ _d∈Finset.Ico u v,(1:ℚ)/v := by simp [Nat.card_Ico,div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have h:=Finset.mem_Ico.mp hd
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<d by omega)) (by exact_mod_cast h.2.le)

theorem full_five_mass (A:ℕ) (hA:0<A) :
    77/60≤bandMass (Finset.Icc A (5*A)) := by
  have ha:(0:ℚ)<A:=by exact_mod_cast hA
  have h1:=full_band_lower A (2*A) hA (by omega)
  have h2:=full_band_lower (2*A) (3*A) (by omega) (by omega)
  have h3:=full_band_lower (3*A) (4*A) (by omega) (by omega)
  have h4:=full_band_lower (4*A) (5*A) (by omega) (by omega)
  have e1:2*A-A=A:=by omega
  have e2:3*A-2*A=A:=by omega
  have e3:4*A-3*A=A:=by omega
  have e4:5*A-4*A=A:=by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  push_cast at h1 h2 h3 h4
  have t1:(A:ℚ)/(2*A)=1/2:=by field_simp <;> ring
  have t2:(A:ℚ)/(3*A)=1/3:=by field_simp <;> ring
  have t3:(A:ℚ)/(4*A)=1/4:=by field_simp <;> ring
  have t4:(A:ℚ)/(5*A)=1/5:=by field_simp <;> ring
  rw [t1] at h1
  rw [t2] at h2
  rw [t3] at h3
  rw [t4] at h4
  have h12:=Finset.sum_Ico_consecutive (fun d:ℕ=>(1:ℚ)/d) (show A≤2*A by omega) (show 2*A≤3*A by omega)
  have h123:=Finset.sum_Ico_consecutive (fun d:ℕ=>(1:ℚ)/d) (show A≤3*A by omega) (show 3*A≤4*A by omega)
  have h1234:=Finset.sum_Ico_consecutive (fun d:ℕ=>(1:ℚ)/d) (show A≤4*A by omega) (show 4*A≤5*A by omega)
  have hsub:Finset.Ico A (5*A)⊆Finset.Icc A (5*A):=by intro d hd;exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hd).1,(Finset.mem_Ico.mp hd).2.le⟩
  have hm:=bandMass_mono hsub
  change (∑ d∈Finset.Ico A (5*A),(1:ℚ)/d)≤bandMass (Finset.Icc A (5*A)) at hm
  linarith

#print axioms mandatory_quarter_mass
#print axioms full_five_mass
end Erdos287.FreeLayerLift
