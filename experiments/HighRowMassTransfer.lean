import HighRowMassCascade
import ActualSharedGridNumerator
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def highCascadeActual (p:ℕ) (A:Finset ℕ) : Finset ℕ :=
  (highCascadeEven p∪A).image (fun j=>p*j)

theorem highCascade_actual_mass (p:ℕ) (A:Finset ℕ) (hp:0<p) :
    gridMass (highCascadeActual p A)=highCascadeMass p A := by
  classical
  unfold gridMass highCascadeActual highCascadeMass
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact Nat.eq_of_mul_eq_mul_left hp hab

theorem highCascade_prime_row (S:Finset ℕ) (p:ℕ) (hp:p∈highCascadeRows)
    (hS:S⊆Finset.Icc 224 900) (hEven:∀ n∈Finset.Icc 224 900,n%2=0→n∈S)
    (hs:gridMass S=1) :
    gridMass (S.filter (fun n=>p∣n)) ∈ highCascadeMenu p := by
  classical
  have hprime:p.Prime:=by
    have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
    rcases hp' with rfl|rfl|rfl <;> decide
  have hp0:=hprime.pos
  let J:Finset ℕ:=(highCascadeCofactors p).filter (fun j=>p*j∈S)
  let A:=J.filter (fun j=>j%2=1)
  have hJ:J⊆highCascadeCofactors p:=Finset.filter_subset _ _
  have hA:A⊆highCascadeOdd p:=by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hJ (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  have hEq:highCascadeEven p∪A=J:=by
    ext j
    simp only [Finset.mem_union,highCascadeEven,A,Finset.mem_filter,J]
    constructor
    · intro h
      rcases h with ⟨hj,he⟩|⟨hj,ho⟩
      · refine ⟨hj,hEven (p*j) (Finset.mem_Icc.mpr ?_) ?_⟩
        · have h:=Finset.mem_Icc.mp hj
          try dsimp [highCascadeCofactors] at h
          have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
          rcases hp' with rfl|rfl|rfl <;> norm_num at h ⊢ <;> omega
        · simp [Nat.mul_mod,he]
      · exact hj
    · intro h
      by_cases he:j%2=0
      · exact Or.inl ⟨h.1,he⟩
      · exact Or.inr ⟨h,by omega⟩
  have hrow:highCascadeActual p A=S.filter (fun n=>p∣n):=by
    unfold highCascadeActual
    rw [hEq]
    ext n
    simp only [Finset.mem_image,Finset.mem_filter,J]
    constructor
    · rintro ⟨j,⟨hj,hjs⟩,rfl⟩
      exact ⟨hjs,dvd_mul_right _ _⟩
    · rintro ⟨hn,⟨j,rfl⟩⟩
      refine ⟨j,⟨Finset.mem_Icc.mpr ?_,hn⟩,rfl⟩
      have h:=Finset.mem_Icc.mp (hS hn)
      change (224+p-1)/p≤j ∧ j≤900/p
      have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
      rcases hp' with rfl|rfl|rfl <;> norm_num at h ⊢ <;> omega
  have hC:0<highCascadeGrid p:=by
    have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
    rcases hp' with rfl|rfl|rfl <;> decide
  have hpC:¬p∣highCascadeGrid p:=by
    have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
    rcases hp' with rfl|rfl|rfl <;> decide
  let T:=S.filter (fun n=>¬p∣n)
  let D:=((Finset.Icc 224 900).filter (fun n=>¬p∣n)).lcm id
  have hD:0<D:=by
    have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
    rcases hp' with rfl|rfl|rfl <;> decide +kernel
  have hpD:¬p∣D:=by
    have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
    rcases hp' with rfl|rfl|rfl <;> decide +kernel
  have ht:∀ n∈T,0<n∧n∣D:=by
    intro n hn
    have hh:=Finset.mem_filter.mp hn
    exact ⟨by have :=Finset.mem_Icc.mp (hS hh.1);omega,Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hS hh.1,hh.2⟩)⟩
  have hj:∀ j∈J,0<j∧j∣highCascadeGrid p:=by
    intro j hj
    have h:=Finset.mem_Icc.mp (hJ hj)
    exact ⟨by
      have hp':p=41∨p=47∨p=59:=by simpa [highCascadeRows] using hp
      rcases hp' with rfl|rfl|rfl <;> norm_num at h <;> omega,
      Finset.dvd_lcm (hJ hj)⟩
  have hm:highCascadeMass p A=gridMass (S.filter (fun n=>p∣n)):=by rw [←highCascade_actual_mass p A hp0,hrow]
  have hsum:highCascadeMass p A+gridMass T=1:=by
    rw [hm]
    unfold gridMass T at *
    rw [Finset.sum_filter_add_sum_filter_not] 
    exact hs
  have hsum':(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=1:=by
    simpa [highCascadeMass,hEq,gridMass] using hsum
  have hpass:=actual_shared_grid_numerator J T p (highCascadeGrid p) D hprime hC hD hpC hpD hj ht hsum'
  have hpN:p∣∑ j∈J,highCascadeGrid p/j := (dvd_mul_right p _).trans hpass
  rw [←hm]
  exact Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,by rwa [hEq]⟩,rfl⟩

#print axioms highCascade_actual_mass
#print axioms highCascade_prime_row
end Erdos287
