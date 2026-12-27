import ActualQuadrupleTransfer
open scoped BigOperators
namespace Erdos287
/-- A nonempty positive selected maximal row has a quantitative
reciprocal mass floor once the sparse occupancy test forces
at least r+1 carriers. -/
theorem positive_row_mass_floor (S:Finset ℕ) (M p e K r:ℕ)
    (hp:p.Prime) (he:0<e) (hM:0<M)
    (hS:∀ n∈S,0<n∧n≤M)
    (hK:¬p^e∣K) (hg:(gridMass S).den∣K)
    (hr:0<r) (hsize:r*(M/p^e)^(r-1)<p)
    (hn:∃ n∈S,p^e∣n):
    ((r+1:ℕ):ℚ)/M≤gridMass (S.filter (fun n=>p^e∣n)):=by
  classical
  let J:=maxPowerCofactors S p e
  let T:=S.filter (fun n=>p^e∣n)
  have hc:=actual_positive_occupancy_lower S M p e K r hp he hS hK hg hr hsize hn
  have hT:J.image (fun j=>p^e*j)=T:=by
    ext n
    constructor
    · intro hn
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
      exact Finset.mem_filter.mpr ⟨(max_power_cofactor_carrier S p e j hp).mp hj,dvd_mul_right _ _⟩
    · intro hn
      obtain ⟨hS,hd⟩:=Finset.mem_filter.mp hn
      obtain ⟨j,he⟩:=hd
      exact Finset.mem_image.mpr ⟨j,(max_power_cofactor_carrier S p e j hp).mpr (he ▸ hS),he.symm⟩
  have hcard:T.card=J.card:=by
    rw [←hT,Finset.card_image_of_injective _ (fun i j h=>Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h)]
  have hcard':(r+1:ℕ)≤T.card:=by rw [hcard];exact hc
  have hMq:(0:ℚ)<M:=by exact_mod_cast hM
  unfold gridMass
  calc
    _≤(T.card:ℚ)/M:=div_le_div_of_nonneg_right (by exact_mod_cast hcard') hMq.le
    _=∑ _n∈T,(1:ℚ)/M:=by simp [div_eq_mul_inv]
    _≤_:=Finset.sum_le_sum (fun n hn=>(div_le_div_iff_of_pos_left (by norm_num) hMq
      (by exact_mod_cast (hS n (Finset.mem_filter.mp hn).1).1)).mpr (by exact_mod_cast (hS n (Finset.mem_filter.mp hn).1).2))
#print axioms positive_row_mass_floor
end Erdos287
