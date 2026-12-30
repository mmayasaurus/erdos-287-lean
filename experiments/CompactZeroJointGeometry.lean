import CompactDyadicAnchorVal
import CompactZeroRowGeometry
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H L V:ℕ} {e:ℕ→ℕ}

theorem zero_joint_geometry (F:AdaptedMenuFamily H 0 V e (anchorSet e)) (B E R:ℕ) (d:ℕ→ℕ)
    (hParity:∀ p∈oddFamily H,∀ i<e p,∀ k∈F.menu p i,Even k∨p=3∨p=5) (h3:3∈oddFamily H) (h5:5∈oddFamily H)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B) (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hB:1000≤B) (hpos:∀ p∈oddFamily H,0<e p)
    (hper3:12∣e 3+1) (hper5:12∣e 5+1)
    (hV:V<E-R+1) (hE:3≤E-R+1)
    (hdy:∀ j,0<j→j≤E-R→(B+4)/5<d j∧d j<B∧2≤d j∧(d j).factorization 2=j ∧
      (∀ q∈oddFamily H,¬q∣d j) ∧ d j∉anchorSet e):
    let O:=(oddFamily H).biUnion F.row
    let Y:=(Finset.Icc 1 (E-R)).image d
    let Z:=dyadicTrim ((B+4)/5) B E R
    (∀ p∈oddFamily H,∀ x∈F.row p,(B+4)/5<x∧x<B∧x∉Z) ∧
    (∀ j,0<j→j≤E-R→(B+4)/5<d j∧d j<B∧2≤d j∧(d j).factorization 2=j∧
      (∀ q∈oddFamily H,¬q∣d j)∧d j∉Z) ∧
    Disjoint O Y ∧ (∀ x∈O∪Y∪Z,x+1∉O∪Y∪Z) := by
  dsimp only
  let I:=oddFamily H
  let O:=I.biUnion F.row
  let Y:=(Finset.Icc 1 (E-R)).image d
  let Z:=dyadicTrim ((B+4)/5) B E R
  let U:=O∪Y∪Z
  have hg:∀ p∈I,∀ x∈F.row p,(B+4)/5<x∧x<B∧(Even x∨(p=3∧x=3^(e 3))∨(p=5∧x=5^(e 5)))∧p∣x∧x.factorization 2≤V∧∀ q∈I,p<q→¬q∣x:=
    fun p hp x hx=>F.zero_row_geometry B p hp hParity (hlo p hp) (hhi p hp) hB x hx
  have hz:∀ x∈Z,2^(E-R+1)∣x:=fun x hx=>(Finset.mem_filter.mp hx).2
  have hO:∀ p∈I,∀ x∈F.row p,(B+4)/5<x∧x<B∧x∉Z:=by
    intro p hp x hx
    have hh:=hg p hp x hx
    refine ⟨hh.1,hh.2.1,?_⟩
    intro h
    have hfac: E-R+1≤x.factorization 2:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) (by omega:x≠0)).mp (hz x h)
    omega
  have hY:∀ j,0<j→j≤E-R→(B+4)/5<d j∧d j<B∧2≤d j∧(d j).factorization 2=j∧
    (∀ q∈I,¬q∣d j)∧d j∉Z:=by
    intro j hj hj'
    obtain ⟨h1,h2,h3',h4,h5',h6⟩:=hdy j hj hj'
    refine ⟨h1,h2,h3',h4,h5',?_⟩
    intro h
    have hh: E-R+1≤(d j).factorization 2:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) (by omega:d j≠0)).mp (hz _ h)
    omega
  refine ⟨hO,hY,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
    have hj':=Finset.mem_Icc.mp hj
    exact (hdy j (by omega) hj'.2).2.2.2.2.1 p hp (hg p hp _ hx).2.2.2.1
  · have hAnch:∀ x∈anchorSet e,x∉U:=by
      intro x hx hu
      rcases Finset.mem_union.mp hu with hu|hu
      · rcases Finset.mem_union.mp hu with ho|hy
        · obtain ⟨p,hp,ho⟩:=Finset.mem_biUnion.mp ho
          obtain ⟨i,hi,hxo⟩:=Finset.mem_biUnion.mp ho
          exact (F.layer_geometry B p i hp (Finset.mem_range.mp hi) (hlo p hp) (hhi p hp) hB x hxo).2.2.2.2.2.2 (by omega) hx
        · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
          have hj':=Finset.mem_Icc.mp hj
          exact (hdy j (by omega) hj'.2).2.2.2.2.2 hx
      · have hh:8∣x:=dvd_trans (by rw [←show 2^3=8 by decide];exact pow_dvd_pow _ hE) (hz x hu)
        exact anchor_not_eight e hper3 hper5 x hx hh
    have hpar:∀ x∈U,Even x∨x=3^(e 3)∨x=5^(e 5):=by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
          rcases (hg p hp x hx).2.2.1 with he|he|he
          · exact Or.inl he
          · exact Or.inr (Or.inl he.2)
          · exact Or.inr (Or.inr he.2)
        · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
          have hj':=Finset.mem_Icc.mp hj
          have hh:=hdy j (by omega) hj'.2
          have hnd:2∣d j:=(Nat.Prime.dvd_iff_one_le_factorization (by decide:Nat.Prime 2) (by omega:d j≠0)).mpr (by omega)
          exact Or.inl (even_iff_two_dvd.mpr hnd)
      · have hh:2∣x:=dvd_trans (by rw [←pow_one 2]; exact pow_dvd_pow _ (by omega)) (hz x hx)
        exact Or.inl (even_iff_two_dvd.mpr hh)
    apply two_odd_pool_separated U _ _ hpar
    · exact ⟨hAnch _ (by simp [anchorSet]),hAnch _ (by simp [anchorSet])⟩
    · exact ⟨hAnch _ (by simp [anchorSet]),hAnch _ (by simp [anchorSet])⟩

#print axioms zero_joint_geometry
end Erdos287.FreeLayerLift.AdaptedMenuFamily
