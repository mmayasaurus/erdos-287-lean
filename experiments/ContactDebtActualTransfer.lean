import ContactDebt171
import ActualSharedGridNumerator
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def debt171ActualRow (S:Finset ℕ) (p:ℕ):Finset ℕ :=
  (debt171Cofactors p).filter (fun j=>p*j∈S)

theorem debt171_row_image (S:Finset ℕ) (p:ℕ) (hp:p∈debt171Rows)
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
    have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
    rcases hp' with rfl|rfl|rfl|rfl|rfl <;> norm_num at hh ⊢ <;> omega

theorem debt171_actual_row_mass (S:Finset ℕ) (p:ℕ) (hp:p∈debt171Rows)
    (hS:S⊆Finset.Icc 26 171):
    debt171Mass p (debt171ActualRow S p)=gridMass (S.filter (fun n=>p∣n)):=by
  have hp0:0<p:=by
    have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
    omega
  rw [←debt171_row_image S p hp hS]
  unfold gridMass debt171Mass
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact Nat.eq_of_mul_eq_mul_left hp0 hab

theorem debt171_actual_menu (S:Finset ℕ) (p:ℕ) (hp:p∈debt171Rows)
    (hS:S⊆Finset.Icc 26 171) (hs:gridMass S=1):
    debt171ActualRow S p∈debt171Menu p:=by
  classical
  have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
  have hprime:p.Prime:=by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> decide
  let J:=debt171ActualRow S p
  let C:=debt171Grid p
  let T:=S.filter (fun n=>¬p∣n)
  let D:=((Finset.Icc 26 171).filter (fun n=>¬p∣n)).lcm id
  have hJ:J⊆debt171Cofactors p:=Finset.filter_subset _ _
  have hC:0<C:=by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hpC:¬p∣C:=by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hD:0<D:=by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hpD:¬p∣D:=by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have ht:∀ n∈T,0<n∧n∣D:=by
    intro n hn
    have hh:=Finset.mem_filter.mp hn
    exact ⟨by have :=Finset.mem_Icc.mp (hS hh.1);omega,Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hS hh.1,hh.2⟩)⟩
  have hj:∀ j∈J,0<j∧j∣C:=by
    intro j hj
    have h:=Finset.mem_Icc.mp (hJ hj)
    exact ⟨by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> norm_num at h <;> omega,Finset.dvd_lcm (hJ hj)⟩
  have hsum:debt171Mass p J+gridMass T=1:=by
    rw [debt171_actual_row_mass S p hp hS]
    unfold gridMass T at *
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hs
  have hsum':(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=1:=by
    simpa [debt171Mass,gridMass] using hsum
  have hpass:=actual_shared_grid_numerator J T p C D hprime hC hD hpC hpD hj ht hsum'
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ,(dvd_mul_right p _).trans hpass⟩
#print axioms debt171_actual_menu
end Erdos287
