import CompactUnalignedFull
import CompactCofactorActualLift
import CompactTinyRowLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def unalignedLayer (B p e i:ℕ):Finset ℕ:=
  (unalignedMenu B p (e-i)).image (fun k=>p^(e-i)*k)
def unalignedRow (B p e:ℕ):Finset ℕ:=
  (Finset.range e).biUnion (unalignedLayer B p e)

theorem unaligned_layer_geometry (B p e i:ℕ) (hp:p.Prime) (hbig:1000≤p)
    (hB:p^(e+1)≤B) (hi:i<e) (hB0:1000≤B) (h5:5∣B) (d:ℕ) (hd:d∈unalignedLayer B p e i):
    (B+4)/5<d ∧ d<B ∧ 8∣d ∧ p∣d ∧
      d.factorization 2≤Nat.log 2 (8*p) ∧ (∀ q:ℕ,q.Prime→p<q→¬q∣d) := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  have hpow:p^(e-i+1)≤B:=(Nat.pow_le_pow_right hp.pos (by omega)).trans hB
  obtain ⟨h8,hl,hu,hval,hnd⟩:=(unaligned_menu_props B p (e-i) hp hbig hpow).2 k hk
  -- The lower menu inequality is strict (the tag construction requires X+1).
  have hstrict:20*B<100*(p^(e-i)*k):=by
    obtain ⟨l,hl',rfl⟩:=Finset.mem_image.mp hk
    let t:=unalignedTag B p (e-i)
    let X:=B/(p^(e-i)*t)
    have ht:0<p^(e-i)*t:=Nat.mul_pos (pow_pos hp.pos _) (by dsimp [t,unalignedTag];positivity)
    have hX:B<(p^(e-i)*t)*(X+1):=by
      dsimp [X];exact (Nat.div_lt_iff_lt_mul ht).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
    have hh:=Finset.mem_Icc.mp hl'
    have hm:=Nat.mul_le_mul_left (p^(e-i)*t) (show X+1≤40*l by have hh':(X+40)/40≤l:=hh.1;omega)
    change 20*B<100*(p^(e-i)*(8*t*l))
    nlinarith only [hX,hm]
  refine ⟨?_,by omega,dvd_mul_of_dvd_right h8 _,dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _,?_,?_⟩
  · obtain ⟨b,hb⟩:=h5;omega
  · have hn:¬2∣p:=by
      intro h
      have :=(Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) hp).mp h
      omega
    have hn':¬2∣p^(e-i):=fun h=>hn ((by decide:Nat.Prime 2).dvd_of_dvd_pow h)
    have hk0:0<k:=by
      by_contra! h
      have hkz:k=0:=by omega
      simp [hkz] at hstrict
    rw [mul_comm,odd_scale_preserves_v2 _ _ (pow_pos hp.pos _) hk0 hn']
    exact hval
  · intro q hq hpq h
    rcases hq.dvd_mul.mp h with h|h
    · exact (ne_of_gt hpq) ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    · exact hnd q hq hpq.le h

theorem unaligned_lower_lift (B p e:ℕ) (hp:p.Prime) (hbig:1000≤p)
    (hB:p^(e+1)≤B) (hB':B<p^(e+2)) (hB0:1000≤B) (h5:5∣B) (N:ℤ) (hN:(p:ℤ)∣N)
    (hfull:∀ j:ℕ,p^(j+1)≤B→∀ x:ZMod p,∃ T⊆unalignedMenu B p j,(∑ k∈T,(k:ZMod p)⁻¹)=x) :
    ∃ T⊆unalignedRow B p e,(p:ℤ)^(e+1)∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  let D:=evenD B
  have hD:0<D:=evenD_pos B
  have hval:D.factorization p=e+1:=tiny_D_val B p (e+1) hp (by omega) hB (by simpa [Nat.add_assoc] using hB')
  have hpd:p∣D:=by
    have hh: p^1∣D:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
    simpa using hh
  let D':=D/p
  have hD':0<D':=Nat.div_pos (Nat.le_of_dvd hD hpd) hp.pos
  have hD'val:D'.factorization p=e:=by
    dsimp [D'];rw [Nat.factorization_div hpd,Finsupp.tsub_apply,hval,hp.factorization_self];omega
  obtain ⟨n,hn⟩:=hN
  have hR:∀ i<e,∀ d∈unalignedLayer B p e i,0<d∧d∣D'∧d=p^(e-i)*(d/p^(e-i))∧((d/p^(e-i):ℕ):ZMod p)≠0:=by
    intro i hi d hd
    have hg:=unaligned_layer_geometry B p e i hp hbig hB hi hB0 h5 d hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have hpow:0<p^(e-i):=pow_pos hp.pos _
    rw [Nat.mul_div_cancel_left _ hpow]
    have hlim:p^(e-i+1)≤B:=(Nat.pow_le_pow_right hp.pos (by omega)).trans hB
    have hnd:=((unaligned_menu_props B p (e-i) hp hbig hlim).2 k hk).2.2.2.2 p hp le_rfl
    have hdiv:p^(e-i)*k∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩)
    have hvalk:k.factorization p=0:=Nat.factorization_eq_zero_of_not_dvd hnd
    have hk0:0<k:=by
      by_contra! hh
      apply hnd
      have hkz:k=0:=by omega
      simp [hkz]
    have hv:(p^(e-i)*k).factorization p=e-i:=by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk0.ne',Finsupp.add_apply,Nat.factorization_pow_self hp,hvalk,add_zero]
    have hqval:(D/(p^(e-i)*k)).factorization p=i+1:=by
      rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hval,hv];omega
    have hpos:0<D/(p^(e-i)*k):=Nat.div_pos (Nat.le_of_dvd hD hdiv) (by omega)
    have hpquot:p∣D/(p^(e-i)*k):=by
      have hh:= (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (show 1≤(D/(p^(e-i)*k)).factorization p by omega)
      simpa using hh
    obtain ⟨v,hv'⟩:=hpquot
    have hDprod:D=(p^(e-i)*k)*(p*v):=by rw [←hv',Nat.mul_div_cancel' hdiv]
    have hDprod':D'= (p^(e-i)*k)*v:=by
      dsimp [D']; rw [hDprod,show p^(e-i)*k*(p*v)=p*(p^(e-i)*k*v) by ring,Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨by omega,⟨v,hDprod'⟩,rfl,fun hz=>hnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  have hmenu:∀ i<e,∀ r:ZMod p,∃ T⊆unalignedLayer B p e i,(∑ d∈T,((d/p^(e-i):ℕ):ZMod p)⁻¹)=r:=by
    intro i hi r
    have hlim:p^(e-i+1)≤B:=(Nat.pow_le_pow_right hp.pos (by omega)).trans hB
    obtain ⟨A,hA,ha⟩:=hfull (e-i) hlim r
    have hpow:0<p^(e-i):=pow_pos hp.pos _
    refine ⟨A.image (fun k=>p^(e-i)*k),Finset.image_subset_image hA,?_⟩
    rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpow h)]
    simpa [Nat.mul_div_cancel_left _ hpow] using ha
  obtain ⟨T,hT,ht⟩:=complete_cofactor_lift D' p e hp hD' hD'val (unalignedLayer B p e) (fun i d=>d/p^(e-i)) n hR hmenu
  refine ⟨T,hT,?_⟩
  have hweights:∀ d∈T,D/d=p*(D'/d):=by
    intro d hd
    obtain ⟨i,hi,hdi⟩:=Finset.mem_biUnion.mp (hT hd)
    obtain ⟨hd0,hdiv,_,_⟩:=hR i (Finset.mem_range.mp hi) d hdi
    have hDprod:D=p*D':=(Nat.mul_div_cancel' hpd).symm
    rw [hDprod,←Nat.mul_div_cancel' hdiv,show p*(d*(D'/d))=d*(p*(D'/d)) by ring,Nat.mul_div_cancel_left _ hd0]
    rw [Nat.mul_div_cancel' hdiv]
  have hs:∑ d∈T,((D/d:ℕ):ℤ)=(p:ℤ)*∑ d∈T,((D'/d:ℕ):ℤ):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d hd=>by exact_mod_cast hweights d hd)
  change (p:ℤ)^(e+1)∣N+∑ d∈T,((D/d:ℕ):ℤ)
  rw [hn,hs,←mul_add,pow_succ']
  exact mul_dvd_mul_left _ ht

#print axioms unaligned_layer_geometry
#print axioms unaligned_lower_lift
end Erdos287.FreeLayerLift
