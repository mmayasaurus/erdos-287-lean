import CompactAdaptedMenuFamily
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H L V:ℕ} {e:ℕ→ℕ} {K:Finset ℕ}
noncomputable def layer (F:AdaptedMenuFamily H L V e K) (p i:ℕ):Finset ℕ :=
  (F.menu p i).image (fun k=>p^(e p-i)*k)
noncomputable def row (F:AdaptedMenuFamily H L V e K) (p:ℕ):Finset ℕ :=
  (Finset.range (e p)).biUnion (F.layer p)

theorem layer_geometry (F:AdaptedMenuFamily H L V e K) (B p i:ℕ)
    (hp:p∈oddFamily H) (hi:i<e p)
    (hlo:94*p^(e p+1)<100*B) (hhi:100*B<99*p^(e p+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈F.layer p i):
    (B+4)/5<d ∧ d<B ∧ (Even d∨(i=0∧d=p^(e p))) ∧ p∣d ∧
      d.factorization 2≤V ∧ (∀ q∈oddFamily H,p<q→¬q∣d) ∧ (i+1>L→d∉K) := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  obtain ⟨hkl,hkh,hev,hv,hcop,havoid⟩:=(F.props p hp i hi).2.1 k hk
  have hp':=(oddFamily_props H p hp).1
  have hp3:=(oddFamily_props H p hp).2.1
  have hprod:p^(e p-i)*p^(i+1)=p^(e p+1):=by rw [←pow_add,show e p-i+(i+1)=e p+1 by omega]
  have hl:=Nat.mul_le_mul_left (p^(e p-i)) hkl
  have hu:=Nat.mul_le_mul_left (p^(e p-i)) hkh
  have ll:20*p^(e p+1)≤100*(p^(e p-i)*k):=by nlinarith
  have uu:100*(p^(e p-i)*k)≤94*p^(e p+1):=by nlinarith
  refine ⟨by omega,by omega,?_,dvd_mul_of_dvd_left (dvd_pow_self p (by omega:e p-i≠0)) _,?_,?_,havoid⟩
  · rcases hev with h|⟨hi0,rfl⟩
    · exact Or.inl (h.mul_left _)
    · exact Or.inr ⟨hi0,by simp [hi0]⟩
  · have hnd:¬2∣p:=by
      intro hd
      have he:2=p:=(Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) hp').mp hd
      omega
    have hnd':¬2∣p^(e p-i):=fun hd=>hnd ((by decide:Nat.Prime 2).dvd_of_dvd_pow hd)
    have hpos:0<k:=by have :=pow_pos hp'.pos (i+1);omega
    rw [mul_comm,odd_scale_preserves_v2 _ _ (pow_pos hp'.pos _) hpos hnd']
    exact hv
  · intro q hq hpq hd
    have hq':=(oddFamily_props H q hq).1
    rcases hq'.dvd_mul.mp hd with h|h
    · exact (ne_of_gt hpq) ((Nat.prime_dvd_prime_iff_eq hq' hp').mp (hq'.dvd_of_dvd_pow h))
    · exact hcop q hq hpq.le h

theorem layer_cover (F:AdaptedMenuFamily H L V e K) (p i:ℕ) (hp:p∈oddFamily H) (hi:i<e p) (x:ZMod p):
    ∃ T⊆F.layer p i,(∑ d∈T,((d/p^(e p-i):ℕ):ZMod p)⁻¹)=x := by
  obtain ⟨A,hA,ha⟩:=(F.props p hp i hi).2.2.1 x
  have hpow:0<p^(e p-i):=pow_pos (oddFamily_props H p hp).1.pos _
  refine ⟨A.image (fun k=>p^(e p-i)*k),Finset.image_subset_image hA,?_⟩
  rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
  simpa [Nat.mul_div_cancel_left _ hpow] using ha

theorem row_lift (F:AdaptedMenuFamily H L V e K) (B p:ℕ) (hp:p∈oddFamily H)
    (he:0<e p) (hpw:p^(e p)≤B) (hlo:94*p^(e p+1)<100*B) (hhi:100*B<99*p^(e p+1)) (hB:1000≤B) (N:ℤ):
    ∃ T⊆F.row p,(p:ℤ)^(e p)∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  have hp':=(oddFamily_props H p hp).1
  apply complete_cofactor_lift (evenD B) p (e p) hp' (evenD_pos B) (tiny_D_val B p (e p) hp' he hpw (by omega))
    (F.layer p) (fun i d=>d/p^(e p-i)) N
  · intro i hi d hd
    have hg:=F.layer_geometry B p i hp hi hlo hhi hB d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have hpow:0<p^(e p-i):=pow_pos hp'.pos _
    rw [Nat.mul_div_cancel_left _ hpow]
    obtain ⟨_,_,_,_,hnd,_⟩:=(F.props p hp i hi).2.1 k hk
    refine ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩),rfl,?_⟩
    intro hz
    exact hnd p hp le_rfl ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · exact fun i hi=>F.layer_cover p i hp hi

theorem row_card (F:AdaptedMenuFamily H L V e K) (p:ℕ) (hp:p∈oddFamily H):
    (F.row p).card≤F.cap*e p:=by
  unfold row
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ i∈Finset.range (e p),F.cap:=
      Finset.sum_le_sum (fun i hi=>Finset.card_image_le.trans (F.props p hp i (Finset.mem_range.mp hi)).1)
    _=F.cap*e p:=by simp [Nat.mul_comm]

#print axioms layer_geometry
#print axioms row_lift
#print axioms row_card
end Erdos287.FreeLayerLift.AdaptedMenuFamily
