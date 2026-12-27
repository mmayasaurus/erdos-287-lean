import TerminalStepCompositeCoverage
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- Reuse the eventual Fourier coverage theorem at a polynomially
enlarged modulus; all cofactors must be units of the new modulus. -/
theorem eventually_composite_cleared_targets (t d:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→2*d≤M→
      ∀ J:Finset ℕ,(∀ j∈J,0<j ∧ j≤H)→H≤8*J.card→
      ∀ q:ℕ,q.Prime→q≤2*d*H^(2*d)→q.Coprime (J.lcm id)→
      ∀ b:ZMod (p*q),∃ A⊆J,∑ j∈A,(((J.lcm id)/j:ℕ):ZMod (p*q))=b := by
  let T:ℕ:=t*(2*d+2)
  have hT:0<T:=by dsimp [T];positivity
  filter_upwards [eventually_general_height_targets T hT] with k h
  intro M B hM hB p H hp hpM hpH hk hdM J hJ hN q hq hqK hqC b
  let C:=J.lcm id
  let m:=p*q
  let M':=M^(2*d+2)
  let B':=(B+1)*(2*d+2)-1
  have hM0:0<M:=hp.pos.trans_le hpM
  have hm:0<m:=Nat.mul_pos hp.pos hq.pos
  have hmM:m≤M':=by
    have hh:H≤M:=hpH.le.trans hpM
    have hpow:H^(2*d)≤M^(2*d):=Nat.pow_le_pow_left hh _
    calc
      m=p*q:=rfl
      _≤M*(2*d*H^(2*d)):=Nat.mul_le_mul hpM hqK
      _≤M*(M*M^(2*d)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul hdM hpow)
      _=M':=by dsimp [M'];rw [show 2*d+2=2*d+1+1 by omega,pow_succ,pow_succ];ring
  have hBpos:0<(B+1)*(2*d+2):=by positivity
  have hM':M'<2^(B'+1):=by
    have he:B'+1=(B+1)*(2*d+2):=by dsimp [B'];omega
    rw [he,pow_mul]
    exact Nat.pow_lt_pow_left hM (by omega)
  have hB':B'<T*(k+1):=by
    have hle:B+1≤t*(k+1):=by omega
    have hh:=Nat.mul_le_mul_right (2*d+2) hle
    dsimp [B',T]
    rw [show t*(2*d+2)*(k+1)=t*(k+1)*(2*d+2) by ring]
    exact lt_of_lt_of_le (Nat.sub_lt hBpos (by decide)) hh
  have hpC:¬p∣C:=by
    intro hd
    obtain ⟨j,hj,hjd⟩:=prime_power_lcm_carrier J p 1 hp (by decide)
      (fun j hj=>(hJ j hj).1) (by simpa [C] using hd)
    exact not_le_of_gt ((hJ j hj).2.trans_lt hpH) (Nat.le_of_dvd (hJ j hj).1 (by simpa using hjd))
  have hCm:C.Coprime m:=Nat.Coprime.mul_right
    (hp.coprime_iff_not_dvd.mpr hpC).symm hqC.symm
  have hunits:∀ j∈J,0<j ∧ j≤H ∧ j.Coprime m:=by
    intro j hj
    exact ⟨(hJ j hj).1,(hJ j hj).2,hCm.of_dvd_left (Finset.dvd_lcm hj)⟩
  have hH:m≥H:= hpH.le.trans (by dsimp [m];nlinarith [hq.pos])
  have hc:=h M' B' hM' hB' m H hm hmM hH hk J hunits hN
  have hCunit:IsUnit (C:ZMod m):=ZMod.isUnit_iff_coprime _ _ |>.mpr hCm
  have hmul:(C:ZMod m)*(C:ZMod m)⁻¹=1:=ZMod.mul_inv_of_unit _ hCunit
  obtain ⟨A,hA,hAs⟩:=hc ((C:ZMod m)⁻¹*b)
  refine ⟨A,hA,?_⟩
  have hw:∀ j∈A,((C/j:ℕ):ZMod m)=(C:ZMod m)*(j:ZMod m)⁻¹:=by
    intro j hj
    have hd:j∣C:=Finset.dvd_lcm (hA hj)
    have he:((C/j:ℕ):ZMod m)*(j:ZMod m)=(C:ZMod m):=by rw [←Nat.cast_mul,Nat.div_mul_cancel hd]
    have hu:IsUnit (j:ZMod m):=ZMod.isUnit_iff_coprime _ _ |>.mpr (hunits j (hA hj)).2.2
    calc
      _=((C/j:ℕ):ZMod m)*((j:ZMod m)*(j:ZMod m)⁻¹):=by rw [ZMod.mul_inv_of_unit _ hu,mul_one]
      _=(C:ZMod m)*(j:ZMod m)⁻¹:=by rw [←mul_assoc,he]
  change ∑ j∈A,((C/j:ℕ):ZMod m)=b
  rw [Finset.sum_congr rfl hw,←Finset.mul_sum,hAs,←mul_assoc,hmul,one_mul]

#print axioms eventually_composite_cleared_targets
end Erdos287
