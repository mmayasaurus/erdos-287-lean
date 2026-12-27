import ForcedDebt171
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def forced171Rows : Finset ℕ := {31,37,41,53,79,89,97}

theorem forced171_row_image (S:Finset ℕ) (p:ℕ) (hp:p∈forced171Rows)
    (hS:S⊆Finset.Icc 26 171):
    (debt171ActualRow S p).image (fun j=>p*j)=S.filter (fun n=>p∣n):=by
  ext n
  simp only [debt171ActualRow,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨j,⟨hj,hjS⟩,rfl⟩
    exact ⟨hjS,dvd_mul_right _ _⟩
  · rintro ⟨hn,⟨j,rfl⟩⟩
    refine ⟨j,⟨Finset.mem_Icc.mpr ?_,hn⟩,rfl⟩
    have hh:=Finset.mem_Icc.mp (hS hn)
    have hp':p=31∨p=37∨p=41∨p=53∨p=79∨p=89∨p=97:=by simpa [forced171Rows] using hp
    rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hh ⊢ <;> omega

theorem forced171_actual_row_mass (S:Finset ℕ) (p:ℕ) (hp:p∈forced171Rows)
    (hS:S⊆Finset.Icc 26 171):
    debt171Mass p (debt171ActualRow S p)=gridMass (S.filter (fun n=>p∣n)):=by
  have hp0:0<p:=by
    have hp':p=31∨p=37∨p=41∨p=53∨p=79∨p=89∨p=97:=by simpa [forced171Rows] using hp
    omega
  rw [←forced171_row_image S p hp hS]
  unfold gridMass debt171Mass
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact Nat.eq_of_mul_eq_mul_left hp0 hab

theorem forced171_actual_menu (S:Finset ℕ) (p:ℕ) (hp:p∈forced171Rows)
    (hS:S⊆Finset.Icc 26 171) (hs:gridMass S=1):
    debt171ActualRow S p∈debt171Menu p:=by
  classical
  have hp':p=31∨p=37∨p=41∨p=53∨p=79∨p=89∨p=97:=by simpa [forced171Rows] using hp
  have hprime:p.Prime:=by rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let J:=debt171ActualRow S p
  let C:=debt171Grid p
  let T:=S.filter (fun n=>¬p∣n)
  let D:=((Finset.Icc 26 171).filter (fun n=>¬p∣n)).lcm id
  have hJ:J⊆debt171Cofactors p:=Finset.filter_subset _ _
  have hC:0<C:=by rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hpC:¬p∣C:=by rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hD:0<D:=by rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hpD:¬p∣D:=by rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have ht:∀ n∈T,0<n∧n∣D:=by
    intro n hn
    have hh:=Finset.mem_filter.mp hn
    exact ⟨by have :=Finset.mem_Icc.mp (hS hh.1);omega,Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hS hh.1,hh.2⟩)⟩
  have hj:∀ j∈J,0<j∧j∣C:=by
    intro j hj
    have h:=Finset.mem_Icc.mp (hJ hj)
    exact ⟨by rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at h <;> omega,Finset.dvd_lcm (hJ hj)⟩
  have hsum:debt171Mass p J+gridMass T=1:=by
    rw [forced171_actual_row_mass S p hp hS]
    unfold gridMass T at *
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hs
  have hsum':(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=1:=by
    simpa [debt171Mass,gridMass] using hsum
  have hpass:=actual_shared_grid_numerator J T p C D hprime hC hD hpC hpD hj ht hsum'
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ,(dvd_mul_right p _).trans hpass⟩
#print axioms forced171_actual_menu

theorem forced171_local_omissions :
    ∀ p∈forced171Rows,∀ A∈debt171Menu p,
    (p=31→4∉A) ∧ (p=37→1∉A∧3∉A) ∧ (p=41→1∉A) ∧
    (p=53→1∉A) ∧ (p=79→1∉A) ∧ (p=89→1∉A) ∧ (p=97→1∉A):=by decide +kernel

theorem forced171_omitted (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171) (hs:gridMass S=1):
    41∉S∧53∉S∧37∉S∧79∉S∧89∉S∧97∉S∧111∉S∧124∉S:=by
  have hn (p j:ℕ) (hp:p∈forced171Rows)
      (hj: j∈debt171Cofactors p)
      (hno:j∉debt171ActualRow S p):p*j∉S:=by
    intro hm
    exact hno (Finset.mem_filter.mpr ⟨hj,hm⟩)
  have h31:=forced171_local_omissions 31 (by decide) _ (forced171_actual_menu S 31 (by decide) hS hs)
  have h37:=forced171_local_omissions 37 (by decide) _ (forced171_actual_menu S 37 (by decide) hS hs)
  have h41:=forced171_local_omissions 41 (by decide) _ (forced171_actual_menu S 41 (by decide) hS hs)
  have h53:=forced171_local_omissions 53 (by decide) _ (forced171_actual_menu S 53 (by decide) hS hs)
  have h79:=forced171_local_omissions 79 (by decide) _ (forced171_actual_menu S 79 (by decide) hS hs)
  have h89:=forced171_local_omissions 89 (by decide) _ (forced171_actual_menu S 89 (by decide) hS hs)
  have h97:=forced171_local_omissions 97 (by decide) _ (forced171_actual_menu S 97 (by decide) hS hs)
  exact ⟨hn 41 1 (by decide) (by decide) (h41.2.2.1 rfl),
      hn 53 1 (by decide) (by decide) (h53.2.2.2.1 rfl),
      hn 37 1 (by decide) (by decide) (h37.2.1 rfl).1,
      hn 79 1 (by decide) (by decide) (h79.2.2.2.2.1 rfl),
      hn 89 1 (by decide) (by decide) (h89.2.2.2.2.2.1 rfl),
      hn 97 1 (by decide) (by decide) (h97.2.2.2.2.2.2 rfl),
      hn 37 3 (by decide) (by decide) (h37.2.1 rfl).2,
      hn 31 4 (by decide) (by decide) (h31.1 rfl)⟩

theorem forced171_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hg:gapSafe S 26 171) (hs:gridMass S=1):False:=by
  obtain ⟨h41,h53,h37,h79,h89,h97,h111,h124⟩:=forced171_omitted S hS hs
  have h40:40∈S := (hg.2.2 40 (by decide) (by decide)).resolve_right h41
  have h54:54∈S := (hg.2.2 53 (by decide) (by decide)).resolve_left h53
  have h75:75∈S := by
    -- 37's second multiple is also forbidden.
    have hh:=forced171_actual_menu S 37 (by decide) hS hs
    have hh2 : ∀ A∈debt171Menu 37,2∉A:=by decide +kernel
    have hn : 74∉S:=fun h=>hh2 _ hh (Finset.mem_filter.mpr ⟨by decide,h⟩)
    exact (hg.2.2 74 (by decide) (by decide)).resolve_left hn
  have h80:80∈S := (hg.2.2 79 (by decide) (by decide)).resolve_left h79
  have h90:90∈S := (hg.2.2 89 (by decide) (by decide)).resolve_left h89
  have h98:98∈S := (hg.2.2 97 (by decide) (by decide)).resolve_left h97
  have h112:112∈S := (hg.2.2 111 (by decide) (by decide)).resolve_left h111
  have h125:125∈S := (hg.2.2 124 (by decide) (by decide)).resolve_left h124
  apply forcedDebt171_exclusion S hS _ hg hs
  intro n hn
  have hn':n=26∨n=40∨n=54∨n=75∨n=80∨n=90∨n=98∨n=112∨n=125∨n=171:=by
    simpa [forcedDebt171Required] using hn
  rcases hn' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact hg.1 | exact hg.2.1 | assumption
#print axioms forced171_actual_exclusion
end Erdos287
