import CompactTrimFamily
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TrimFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {B:ℕ} {I:Finset ℕ} {R:ℕ→ℕ}

theorem row_lift (F:TrimFamily B I R) (p:ℕ) (hp:p∈I) (hP:∀ q∈I,q.Prime∧q≤B∧R q≤Nat.log q B)
    (N:ℤ) (hN:(p:ℤ)^R p∣N):
    ∃ T⊆F.row p,(p:ℤ)^Nat.log p B∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  obtain ⟨hp',hpB,hR⟩:=hP p hp
  let e:=Nat.log p B
  have he:0<e:=Nat.log_pos hp'.one_lt hpB
  have hB:0<B:=by have :=hp'.two_le;omega
  have hv:(evenD B).factorization p=e:=tiny_D_val B p e hp' he (Nat.pow_log_le_self _ hB.ne') (Nat.lt_pow_succ_log_self hp'.one_lt B)
  apply trimmed_cofactor_lift (evenD B) p e (R p) hp' (evenD_pos B) hv hR (F.layer p) (fun i d=>d/p^(e-R p-i)) N hN
  · intro i hi d hd
    have hg:=F.layer_geometry p i hp hi d hd (fun q hq=>(hP q hq).1)
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    have hj:0<e-R p-i:=by omega
    have hpw:0<p^(e-R p-i):=pow_pos hp'.pos _
    have hu:=(F.props p hp (e-R p-i) hj (by omega)).2.1 k hk
    rw [Nat.mul_div_cancel_left _ hpw]
    refine ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨?_,hg.2.1.le⟩),rfl,?_⟩
    · by_cases h:1000≤B
      · omega
      · have hpd:p∣p^(e-R p-i)*k:=dvd_mul_of_dvd_left (dvd_pow_self p hj.ne') _
        have :=Nat.le_of_dvd (by omega) hpd
        exact hp'.two_le.trans this
    · intro h
      exact hu.2.2.2.1 p hp le_rfl ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · intro i hi x
    let j:=e-R p-i
    have hj:0<j:=by dsimp [j];omega
    obtain ⟨T,hT,ht⟩:=(F.props p hp j hj (by dsimp [j];omega)).2.2 x
    have hpw:0<p^j:=pow_pos hp'.pos _
    refine ⟨T.image (fun k=>p^j*k),Finset.image_subset_image hT,?_⟩
    rw [Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hpw h)]
    simpa [Nat.mul_div_cancel_left _ hpw,j,e] using ht

theorem cross_divisor (F:TrimFamily B I R) (p q:ℕ) (hp:p∈I) (hq:q∈I) (hpq:q<p)
    (hP:∀ q∈I,q.Prime∧q≤B∧R q≤Nat.log q B)
    (hB:1000≤B) (d:ℕ) (hd:d∈F.row q) :
    (p:ℤ)^Nat.log p B∣((evenD B/d:ℕ):ℤ) := by
  have hg:=F.row_geometry q hq d hd (fun q hq=>(hP q hq).1)
  obtain ⟨hp',hpB,_⟩:=hP p hp
  have hcop:Nat.Coprime (p^(Nat.log p B)) d:=(hp'.coprime_iff_not_dvd.mpr (hg.2.2.2.2.1 p hp hpq)).pow_left _
  have hdiv:d∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hg.2.1.le⟩)
  have hpD:p^(Nat.log p B)∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by
    have hh:=Nat.pow_le_pow_right hp'.pos (show 1≤Nat.log p B from Nat.log_pos hp'.one_lt hpB)
    rw [pow_one] at hh
    exact hp'.two_le.trans hh,Nat.pow_log_le_self _ (by omega)⟩)
  rw [show evenD B=d*(evenD B/d) from (Nat.mul_div_cancel' hdiv).symm] at hpD
  exact_mod_cast hcop.dvd_of_dvd_mul_left hpD

#print axioms row_lift
#print axioms cross_divisor
end Erdos287.FreeLayerLift.TrimFamily
