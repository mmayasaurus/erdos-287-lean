import FiniteSlackMargin
open scoped BigOperators
namespace Erdos287

/-- A known family of independent alternating-component directions
certifies a nonvertex whenever the number of components exceeds
the number of exact equality rows. This is the complete finite
rank/perturbation argument under the displayed component geometry. -/
theorem tight_component_vertex_bound (n r m:ℕ)
    (x:Fin n→ℚ) (A:Fin r→Fin n→ℚ) (L:Fin n→Fin m→ℚ)
    (hx:∀ j,0≤x j∧x j≤1)
    (hg:∀ i j:Fin n,i.val+1=j.val→1≤x i+x j)
    (hLbox:∀ j:Fin n,x j=0∨x j=1→∀ k,L j k=0)
    (hLtight:∀ i j:Fin n,i.val+1=j.val→x i+x j=1→∀ k,L i k+L j k=0)
    (hinj:∀ v:Fin m→ℚ,(∀ j:Fin n,∑ k:Fin m,L j k*v k=0)→v=0)
    (hvertex:∀ y z:Fin n→ℚ,
      (∀ j,0≤y j∧y j≤1∧0≤z j∧z j≤1)→
      (∀ i j:Fin n,i.val+1=j.val→1≤y i+y j∧1≤z i+z j)→
      (∀ i:Fin r,(∑ j:Fin n,A i j*y j)=(∑ j:Fin n,A i j*x j))→
      (∀ i:Fin r,(∑ j:Fin n,A i j*z j)=(∑ j:Fin n,A i j*x j))→
      (∀ j,x j=(y j+z j)/2)→ y=z):
    m≤r:=by
  classical
  by_contra! hm
  let B:Matrix (Fin r) (Fin m) ℚ:=fun i k=>∑ j:Fin n,A i j*L j k
  obtain ⟨v,hv,hker⟩:=component_kernel_exists r m B hm
  let w:Fin n→ℚ:=fun j=>∑ k:Fin m,L j k*v k
  have hw:∀ i:Fin r,∑ j:Fin n,A i j*w j=0:=by
    apply compressed_component_direction n r m A L v
    intro i
    have hh:=congrFun hker i
    exact hh
  let X:ℕ→ℚ:=fun j=>if h:j<n then x ⟨j,h⟩ else 0
  let V:ℕ→ℚ:=fun j=>if h:j<n then w ⟨j,h⟩ else 0
  have hX:∀ j<n,0≤X j∧X j≤1:=by intro j hj;simpa [X,hj] using hx ⟨j,hj⟩
  have hG:∀ j,j+1<n→1≤X j+X (j+1):=by
    intro j hj
    have hj':j<n:=by omega
    simpa [X,hj,hj'] using hg ⟨j,hj'⟩ ⟨j+1,hj⟩ rfl
  have hB:∀ j<n,X j=0∨X j=1→V j=0:=by
    intro j hj hb
    simp only [X,V,dite_eq_left hj] at hb ⊢
    unfold w
    apply Finset.sum_eq_zero
    intro k hk
    rw [hLbox ⟨j,hj⟩ hb k,zero_mul]
  have hT:∀ j,j+1<n→X j+X (j+1)=1→V j+V (j+1)=0:=by
    intro j hj ht
    have hj':j<n:=by omega
    simp only [X,V,dite_eq_left hj,dite_eq_left hj'] at ht ⊢
    unfold w
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k hk
    rw [←add_mul,hLtight ⟨j,hj'⟩ ⟨j+1,hj⟩ rfl ht k,zero_mul]
  obtain ⟨eps,he,hbox,hgap⟩:=gap_direction_exists_step n X V hX hG hB hT
  let y:Fin n→ℚ:=fun j=>x j+eps*w j
  let z:Fin n→ℚ:=fun j=>x j-eps*w j
  have hyz:y=z:=by
    apply hvertex y z
    · intro j
      simpa [X,V,y,z,j.isLt] using hbox j.val j.isLt
    · intro i j hij
      have hi:i.val+1<n:=hij ▸ j.isLt
      have hh:=hgap i.val hi
      have heq:(⟨i.val+1,hi⟩:Fin n)=j:=Fin.ext hij
      simpa [X,V,y,z,i.isLt,hi,heq] using hh
    · intro i
      simp_rw [y,mul_add,←mul_assoc]
      rw [Finset.sum_add_distrib]
      have hh:(∑ j:Fin n,A i j*eps*w j)=eps*(∑ j:Fin n,A i j*w j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hh,hw i,mul_zero,add_zero]
    · intro i
      simp_rw [z,mul_sub,←mul_assoc]
      rw [Finset.sum_sub_distrib]
      have hh:(∑ j:Fin n,A i j*eps*w j)=eps*(∑ j:Fin n,A i j*w j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hh,hw i,mul_zero,sub_zero]
    · intro j
      dsimp [y,z]
      ring
  apply hv
  apply hinj
  intro j
  have hh:=congrFun hyz j
  change x j+eps*w j=x j-eps*w j at hh
  have hm:eps*w j=0:=by linarith
  exact (mul_eq_zero.mp hm).resolve_left he.ne'

#print axioms tight_component_vertex_bound
end Erdos287
