import CompactUnalignedTop
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def unalignedWholeRow (B p e:ℕ):Finset ℕ :=
  (unalignedTopMenu B p (e+1)).image (fun k=>p^(e+1)*k)∪unalignedRow B p e

theorem unaligned_whole_row_lift (B p e:ℕ) (hp:p.Prime) (hbig:1000≤p)
    (hB:p^(e+1)≤B) (hB':B<p^(e+2)) (h5:5∣B) (hB0:1000≤B) (N:ℤ)
    (hfull:∀ j:ℕ,p^(j+1)≤B→∀ x:ZMod p,∃ T⊆unalignedMenu B p j,(∑ k∈T,(k:ZMod p)⁻¹)=x)
    (htop:∀ x:ZMod p,∃ T⊆unalignedTopMenu B p (e+1),(∑ k∈T,(k:ZMod p)⁻¹)=x):
    ∃ T⊆unalignedWholeRow B p e,(p:ℤ)^(e+1)∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  let D:=evenD B
  let C:=(unalignedTopMenu B p (e+1)).image (fun k=>p^(e+1)*k)
  have hD:0<D:=evenD_pos B
  have hval:D.factorization p=e+1:=tiny_D_val B p (e+1) hp (by omega) hB (by simpa [Nat.add_assoc] using hB')
  have hR:∀ d∈C,0<d∧d∣D∧d=p^(e+1)*(d/p^(e+1))∧((d/p^(e+1):ℕ):ZMod p)≠0:=by
    intro d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have ht:0<p^(e+1):=pow_pos hp.pos _
    rw [Nat.mul_div_cancel_left _ ht]
    have hh: B<p^((e+1)+1):=by simpa [Nat.add_assoc] using hB'
    obtain ⟨hl,hu,_,_,hnd⟩:=(unaligned_top_props B p (e+1) hp hbig hh h5 hB0).2 k hk
    exact ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hu.le⟩),rfl,fun h=>hnd p hp le_rfl ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have hmenu:∀ x:ZMod p,∃ T⊆C,(∑ d∈T,((d/p^(e+1):ℕ):ZMod p)⁻¹)=x:=by
    intro x
    obtain ⟨T,hT,ht⟩:=htop x
    have hpow:0<p^(e+1):=pow_pos hp.pos _
    refine ⟨T.image (fun k=>p^(e+1)*k),Finset.image_subset_image hT,?_⟩
    rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
    simpa [Nat.mul_div_cancel_left _ hpow] using ht
  obtain ⟨T,hT,ht⟩:=cofactor_menu_transfer D p (e+1) 0 hp hD hval (by omega) C _ hR hmenu (-(N:ZMod p))
  have hN:(p:ℤ)∣N+∑ d∈T,((D/d:ℕ):ℤ):=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add,Int.cast_sum]
    simp only [pow_zero,Int.ediv_one] at ht
    rw [ht]
    abel
  obtain ⟨U,hU,hu⟩:=unaligned_lower_lift B p e hp hbig hB hB' hB0 h5 _ hN hfull
  have hdis:Disjoint T U:=by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp (hT hx)
    obtain ⟨i,hi,hdi⟩:=Finset.mem_biUnion.mp (hU hx')
    obtain ⟨l,hl,he⟩:=Finset.mem_image.mp hdi
    have hpow: p^(e-i+1)≤B:=(Nat.pow_le_pow_right hp.pos (by omega)).trans hB
    have hnd:=((unaligned_menu_props B p (e-i) hp hbig hpow).2 l hl).2.2.2.2 p hp le_rfl
    have hh:p^(e-i+1)∣p^(e+1)*k:=dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    rw [←he,pow_succ] at hh
    have hp0:0<p^(e-i):=pow_pos hp.pos _
    obtain ⟨m,hm⟩:=hh
    have hmul:p^(e-i)*l=p^(e-i)*(p*m):=by simpa [Nat.mul_assoc] using hm
    exact hnd ⟨m,Nat.eq_of_mul_eq_mul_left hp0 hmul⟩
  refine ⟨T∪U,Finset.union_subset (hT.trans Finset.subset_union_left) (hU.trans Finset.subset_union_right),?_⟩
  rw [Finset.sum_union hdis,←add_assoc]
  exact hu

#print axioms unaligned_whole_row_lift
end Erdos287.FreeLayerLift
