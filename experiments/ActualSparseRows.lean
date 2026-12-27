import SparseSignedMass
open scoped BigOperators
namespace Erdos287
def maxPowerCofactors (S:Finset ℕ) (p e:ℕ):Finset ℕ:=
  (S.filter (fun n=>p^e∣n)).image (fun n=>n/p^e)

theorem max_power_cofactor_carrier (S:Finset ℕ) (p e j:ℕ) (hp:p.Prime):
    j∈maxPowerCofactors S p e ↔ p^e*j∈S:=by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩:=Finset.mem_image.mp h
    have hh:=Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    rw [he] at hh
    rw [mul_comm,hh]
    exact (Finset.mem_filter.mp hn).1
  · intro h
    exact Finset.mem_image.mpr ⟨p^e*j,Finset.mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      by rw [mul_comm,Nat.mul_div_cancel _ (pow_pos hp.pos _)]⟩

theorem actual_positive_occupancy_lower (S:Finset ℕ) (M p e K r:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M)
    (hK:¬p^e∣K) (hg:(gridMass S).den∣K)
    (hr:0<r) (hsize:r*(M/p^e)^(r-1)<p)
    (hn:∃ n∈S,p^e∣n):
    r<(maxPowerCofactors S p e).card:=by
  let J:=maxPowerCofactors S p e
  have hJ:∀ j∈J,0<j∧j≤M/p^e:=by
    intro j hj
    have hn:=hS _ ((max_power_cofactor_carrier S p e j hp).mp hj)
    have hj0:0<j:=by
      by_contra! h
      have he:j=0:=by omega
      simp [he] at hn
    exact ⟨hj0,(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by simpa [mul_comm] using hn.2)⟩
  have hrow:∀ n∈S,p^e∣n↔∃ j∈J,n=p^e*j:=by
    intro n hn
    constructor
    · intro hd
      obtain ⟨j,hj⟩:=hd
      exact ⟨j,(max_power_cofactor_carrier S p e j hp).mpr (hj ▸ hn),hj⟩
    · rintro ⟨j,_,rfl⟩
      exact dvd_mul_right _ _
  have hsub:J.image (fun j=>p^e*j)⊆S:=by
    intro n hn
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    exact (max_power_cofactor_carrier S p e j hp).mp hj
  obtain ⟨n,hn,hd⟩:=hn
  obtain ⟨j,hj,_⟩:=(hrow n hn).mp hd
  have hH:0<M/p^e:=(hJ j hj).1.trans_le (hJ j hj).2
  by_contra! h
  have heq:=actual_sparse_positive_row S J p e (M/p^e) K r hp he hH hr hJ h hrow hsub (fun n hn=>(hS n hn).1) hK hg hsize
  rw [heq] at hj
  exact Finset.notMem_empty _ hj
#print axioms max_power_cofactor_carrier
#print axioms actual_positive_occupancy_lower
end Erdos287
