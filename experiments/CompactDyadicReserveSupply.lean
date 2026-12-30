import CompactAllOddPrimes
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- A low even valuation site in a wide interval, avoiding every
specified odd prime: choose a cofactor 1 modulo 2*M. -/
theorem dyadic_progression_five (B j M:ℕ) (hj:0<j) (hM:0<M)
    (hB: 100*(M+1)*2^j≤B) :
    ∃ F:Finset ℕ,5≤F.card ∧ ∀ d∈F,
      B/4<d ∧ d<3*B/4 ∧ d.factorization 2=j ∧ ∀ q:ℕ,q.Prime→3≤q→q∣M→¬q∣d := by
  let t:=2^j
  let k:=(B/4/t)/(2*M)+1
  let f:ℕ→ℕ:=fun i=>t*(1+2*M*(k+i))
  let F:Finset ℕ:=(Finset.range 5).image f
  have ht:0<t:=by dsimp [t];positivity
  have hK: B/4/t<2*M*k:=by
    have hh:=Nat.mod_add_div (B/4/t) (2*M)
    have hm:=Nat.mod_lt (B/4/t) (show 0<2*M by omega)
    dsimp [k];nlinarith
  have hK2:2*M*k≤B/4/t+2*M:=by
    have hh:=Nat.div_mul_le_self (B/4/t) (2*M)
    dsimp [k];nlinarith
  have hprod: t*(B/4/t)≤B/4:=by simpa [Nat.mul_comm] using Nat.div_mul_le_self (B/4) t
  have hlprod: B/4 < t*(B/4/t+1):=by
    have hh:=Nat.mod_add_div (B/4) t
    have hm:=Nat.mod_lt (B/4) ht
    nlinarith
  have hfit:100*(M+1)*t≤B:=hB
  refine ⟨F,?_,?_⟩
  · unfold F
    rw [Finset.card_image_of_injective _ (show Function.Injective f from ?_)]
    simp
    intro a b h
    dsimp [f] at h
    have he:=Nat.eq_of_mul_eq_mul_left ht h
    have he':k+a=k+b:=Nat.eq_of_mul_eq_mul_left (show 0<2*M by omega) (by omega)
    omega
  · intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    have hi':i<5:=Finset.mem_range.mp hi
    let c:=1+2*M*(k+i)
    have hc:0<c:=by dsimp [c];positivity
    have hmod:c%2=1:=by dsimp [c];rw [show 2*M*(k+i)=2*(M*(k+i)) by ring];omega
    have hb1:B/4<t*c:=by
      have hh:B/4/t+1≤c:=by dsimp [c];nlinarith
      exact hlprod.trans_le (Nat.mul_le_mul_left _ hh)
    have hb2:t*c<3*B/4:=by
      have hu:c≤B/4/t+10*M+1:=by dsimp [c];nlinarith
      have hupper:=Nat.mul_le_mul_left t hu
      have hbudget: 10*M*t+t≤B/4:=by
        have hh:4*(10*M*t+t)≤100*(M+1)*t:=by nlinarith
        omega
      have hsum:t*(B/4/t+10*M+1)=t*(B/4/t)+10*M*t+t:=by ring
      rw [hsum] at hupper
      omega
    change B/4<t*c ∧ t*c<3*B/4 ∧ (t*c).factorization 2=j ∧ _
    refine ⟨hb1,hb2,?_,?_⟩
    · rw [Nat.factorization_mul ht.ne' hc.ne',Finsupp.add_apply,show t=2^j by rfl,Nat.factorization_pow_self (by decide:Nat.Prime 2),
        Nat.factorization_eq_zero_of_not_dvd (show ¬2∣c by omega),add_zero]
    · intro q hq hq3 hqM hd
      rcases hq.dvd_mul.mp hd with h|h
      · have :=Nat.le_of_dvd (by decide:0<2) (hq.dvd_of_dvd_pow h)
        omega
      · have hm:q∣2*M*(k+i):=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqM 2) _
        have he:q∣1:=by
          apply (Nat.dvd_add_iff_left hm).mpr
          exact h
        have :=Nat.le_of_dvd (by decide:0<1) he
        omega

#print axioms dyadic_progression_five
end Erdos287.FreeLayerLift
