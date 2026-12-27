import TightComponentVertexBound
open scoped BigOperators
namespace Erdos287
/-- Explicit labels and signs for tight fractional components
supply the independent directions in the general rank theorem.
Each representative anchors its own parameter with coefficient 1. -/
theorem labeled_component_vertex_bound (n r m:ℕ)
    (x:Fin n→ℚ) (A:Fin r→Fin n→ℚ)
    (c:Fin n→Option (Fin m)) (s:Fin n→ℚ) (rep:Fin m→Fin n)
    (hx:∀ j,0≤x j∧x j≤1)
    (hg:∀ i j:Fin n,i.val+1=j.val→1≤x i+x j)
    (hcbox:∀ j,x j=0∨x j=1→c j=none)
    (hctight:∀ i j:Fin n,i.val+1=j.val→x i+x j=1→
      (c i=none∧c j=none)∨(c i=c j∧s i+s j=0))
    (hrep:∀ k,c (rep k)=some k∧s (rep k)=1)
    (hvertex:∀ y z:Fin n→ℚ,
      (∀ j,0≤y j∧y j≤1∧0≤z j∧z j≤1)→
      (∀ i j:Fin n,i.val+1=j.val→1≤y i+y j∧1≤z i+z j)→
      (∀ i:Fin r,(∑ j:Fin n,A i j*y j)=(∑ j:Fin n,A i j*x j))→
      (∀ i:Fin r,(∑ j:Fin n,A i j*z j)=(∑ j:Fin n,A i j*x j))→
      (∀ j,x j=(y j+z j)/2)→ y=z):
    m≤r:=by
  classical
  let L:Fin n→Fin m→ℚ:=fun j k=>if c j=some k then s j else 0
  apply tight_component_vertex_bound n r m x A L hx hg _ _ _ hvertex
  · intro j hj k
    simp [L,hcbox j hj]
  · intro i j hij ht k
    rcases hctight i j hij ht with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp [L,h1,h2]
    · unfold L
      rw [h1]
      split <;> simp [h2]
  · intro v hv
    funext k
    have h:=hv (rep k)
    have h1:∀ j:Fin m,L (rep k) j=if j=k then 1 else 0:=by
      intro j
      simp [L,(hrep k).1,(hrep k).2,eq_comm]
    simp_rw [h1,ite_mul,one_mul,zero_mul] at h
    simpa using h
#print axioms labeled_component_vertex_bound
end Erdos287
