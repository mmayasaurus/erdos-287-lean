import ConsecutiveSeed
import ReserveCorrection
open scoped BigOperators
namespace Erdos287

/-- Distinct positive consecutive weights give distinct denominators
on a common grid when every weight divides the grid. -/
theorem reciprocal_weight_interval (K m r F:ℕ) (hK:0<K) (hF:0<F)
    (hdiv:∀ i<m,K+i∣F) (hr:r≤m) :
    let C := (Finset.range m).image (fun i=>F/(K+i))
    attainsInterval C (fun n=>F/n)
      (r*K+r*(r-1)/2) (r*K+r*(r-1)/2+r*(m-r)) := by
  classical
  dsimp only
  intro n hlo hhi
  obtain ⟨S,hS,hcard,hsum⟩ := consecutive_index_sum m r (n-r*K) hr (by omega) (by omega)
  have hi : ∀ i∈Finset.range m,F/(K+i)*(K+i)=F := fun i hi=>Nat.div_mul_cancel (hdiv i (Finset.mem_range.mp hi))
  have hpos : ∀ i∈Finset.range m,0<F/(K+i) := by
    intro i hi'
    have he:=hi i hi'
    by_contra! h
    have h0:F/(K+i)=0:=Nat.eq_zero_of_le_zero h
    rw [h0,zero_mul] at he
    omega
  have hinj : Set.InjOn (fun i=>F/(K+i)) (Finset.range m:Finset ℕ) := by
    intro i hi' j hj' he
    have h1 := hi i hi'
    have h2 := hi j hj'
    change F/(K+i)=F/(K+j) at he
    rw [←he] at h2
    have h := Nat.eq_of_mul_eq_mul_left (hpos i hi') (h1.trans h2.symm)
    omega
  refine ⟨S.image (fun i=>F/(K+i)),Finset.image_subset_image hS,?_⟩
  rw [Finset.sum_image (hinj.mono hS)]
  have he : ∀ i∈S,F/(F/(K+i))=K+i := by
    intro i hi'
    exact Nat.div_eq_of_eq_mul_left (hpos i (hS hi')) (by simpa [Nat.mul_comm] using (hi i (hS hi')).symm)
  calc
    _ = ∑ i∈S,(K+i) := Finset.sum_congr rfl he
    _ = S.card*K+∑ i∈S,i := by rw [Finset.sum_add_distrib]; simp
    _ = n := by rw [hcard,hsum]; omega

/-- At any dilation, the even reciprocal reserve is gap-safe in
the complete surrounding interval, and every grid digit in its
fixed-cardinality mass interval is attainable. -/
theorem scaled_reciprocal_reserve (K m r F a b:ℕ)
    (hK:0<K) (hF:0<F) (hr:r≤m)
    (hdiv:∀ i<m,K+i∣F)
    (hsite:∀ i<m,a<F/(K+i) ∧ F/(K+i)<b ∧ (F/(K+i))%2=0)
    (hab:a≤b) :
    ∀ n, r*K+r*(r-1)/2≤n→n≤r*K+r*(r-1)/2+r*(m-r)→
      ∃ V⊆Finset.Icc a b,gapSafe V a b ∧
        (∑ i∈V,(1:ℚ)/i)=(∑ i∈(Finset.Icc a b:Finset ℕ),(1:ℚ)/i)-(n:ℚ)/F := by
  classical
  let C:=(Finset.range m).image (fun i=>F/(K+i))
  have hinterval:=reciprocal_weight_interval K m r F hK hF hdiv hr
  intro n h1 h2
  apply exact_reserve_correction (Finset.Icc a b) C a b F 0 _ _ n _ hF _ _ hinterval h1 h2 (by ring)
  · refine ⟨by simp [hab],by simp [hab],?_⟩
    intro i hi hj
    exact Or.inl (Finset.mem_Icc.mpr ⟨hi,by omega⟩)
  · intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    have hj':j<m:=Finset.mem_range.mp hj
    obtain ⟨hlo,hhi,hpar⟩:=hsite j hj'
    refine ⟨⟨hlo,hhi,Finset.mem_Icc.mpr ⟨hlo.le,hhi.le⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,
      hpar,by omega,?_⟩
    exact ⟨K+j,(Nat.div_mul_cancel (hdiv j hj')).symm⟩
#print axioms reciprocal_weight_interval
#print axioms scaled_reciprocal_reserve
end Erdos287
