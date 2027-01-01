import XingProtectedBadSet
open scoped BigOperators
namespace Erdos287

/-- A dyadic layer of large even denominators is sparse enough for the
arbitrary-deletion allowance, even after removing their neighbors.
The two endpoints are charged separately. -/
theorem xing_sparse_dyadic_omissions (h:ℕ) (hh:8≤h):
    let M:=2^(3*h)
    let D:=2^((h+1)/2+3)
    let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
    2+3*F.card≤2^(5*h/2) := by
  dsimp
  let M:=2^(3*h)
  let D:=2^((h+1)/2+3)
  let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
  have hD:0<D:=by positivity
  have hsub:F.image (fun n=>n/D)⊆Finset.Icc 1 (M/D):=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hi,hd⟩:=Finset.mem_filter.mp hn
    obtain ⟨h1,hM⟩:=Finset.mem_Icc.mp hi
    refine Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right hM⟩
    have hdiv:=Nat.le_of_dvd (by omega : 0<n) hd
    exact Nat.div_pos hdiv hD
  have hc:(F.image (fun n=>n/D)).card=F.card:=by
    apply Finset.card_image_of_injOn
    intro n hn m hm he
    have hn' := (Finset.mem_filter.mp hn).2
    have hm' := (Finset.mem_filter.mp hm).2
    change n/D=m/D at he
    have h1:=Nat.div_mul_cancel hn'
    have h2:=Nat.div_mul_cancel hm'
    rw [he,h2] at h1
    exact h1.symm
  have hcount:F.card≤M/D:=by
    rw [←hc]
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc];simp)
  have he:D*2^(5*h/2-3)=M:=by
    dsimp [D,M]
    rw [←pow_add]
    congr 1
    omega
  have hv:M/D=2^(5*h/2-3):=by
    rw [←he,Nat.mul_div_cancel_left _ hD]
  have hbudget:(2:ℕ)^(5*h/2)=8*2^(5*h/2-3):=by
    conv_lhs=>rw [show 5*h/2=5*h/2-3+3 by omega,pow_add]
    ring
  change 2+3*F.card≤2^(5*h/2)
  have hpos:0<(2:ℕ)^(5*h/2-3):=by positivity
  omega

#print axioms xing_sparse_dyadic_omissions
end Erdos287
