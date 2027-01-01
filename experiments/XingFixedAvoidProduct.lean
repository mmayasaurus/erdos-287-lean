import XingFixedPrimeAvoidInterval
import XingCofactorPlacement
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Preserve an arbitrary fixed prime product in the base pool:
all prime factors in the large band and the completed cofactor
are coprime to the product. Each product is still distinct. -/
theorem xing_fixed_avoid_product (P:Finset ℕ) (r L U X Z D H K:ℕ)
    (hD:0<D) (hX:0<X) (hXZ:X≤Z) (hLU:L≤U)
    (hP:∀ p∈P,p.Prime∧Odd p∧L≤p∧p≤U∧p.Coprime D)
    (hlow:Z<L^r*L) (hwidth:U^r*(2*D*(H+1)+2)≤Z-X)
    (hcount:(K:ℝ)+L.sqrt≤(3:ℝ)*H/4):
    ∃ S:Finset ℕ,K*P.card.choose r≤S.card ∧
      ∀ n∈S,0<n∧Odd n∧n.Coprime D∧X≤n∧n≤Z ∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤U) := by
  classical
  have hex:∀ T:Finset ℕ,∃ C:Finset ℕ,T∈P.powersetCard r→K≤C.card ∧
      ∀ d∈C,0<d∧d<L∧d≤U∧Odd d∧Squarefree d∧d.Coprime D∧
        X≤(∏ p∈T,p)*d∧(∏ p∈T,p)*d≤Z := by
    intro T
    by_cases hT:T∈P.powersetCard r
    · obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hT
      let B:=∏ p∈T,p
      have hB:0<B:=Finset.prod_pos fun p hp=>(hP p (hsub hp)).1.pos
      have hloB:L^r≤B:=by dsimp [B];rw [←hcard,←Finset.prod_const];exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.1
      have hhiB:B≤U^r:=by dsimp [B];rw [←hcard,←Finset.prod_const];exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.1
      let u:=(X+B-1)/B
      let v:=Z/B
      obtain ⟨hu,hplace,hw⟩:=xing_cofactor_placement X Z B hB hX hXZ
      change 0<u at hu
      change (∀ d∈Finset.Icc u v,X≤B*d∧B*d≤Z) at hplace
      change Z-X≤B*(v-u+2) at hw
      have hvL:v<L:=(Nat.div_lt_iff_lt_mul hB).mpr (by simpa [v,mul_comm] using hlow.trans_le (Nat.mul_le_mul_right L hloB))
      have hwidth':2*D*(H+1)+2≤v-u+2:=Nat.le_of_mul_le_mul_left (((Nat.mul_le_mul_right _ hhiB).trans hwidth).trans hw) hB
      have hUV:u+2*D*(H+1)≤v:=by
        have hh:0<2*D*(H+1):=by positivity
        omega
      obtain ⟨C,hC,hprop⟩:=xing_fixed_prime_avoid_interval D u v H hD hu hUV
      have hsq:v.sqrt≤L.sqrt:=Nat.sqrt_le_sqrt hvL.le
      have hsqR:(v.sqrt:ℝ)≤L.sqrt:=by exact_mod_cast hsq
      have hK:(K:ℝ)≤C.card:=by linarith
      refine ⟨C,fun _=>⟨by exact_mod_cast hK,?_⟩⟩
      intro d hd
      obtain ⟨hdu,hdv,hdo,hds,hdcop⟩:=hprop d hd
      obtain ⟨hX',hZ'⟩:=hplace d (Finset.mem_Icc.mpr ⟨hdu,hdv⟩)
      exact ⟨hu.trans_le hdu,hdv.trans_lt hvL,(hdv.trans hvL.le).trans hLU,hdo,hds,hdcop,hX',hZ'⟩
    · exact ⟨∅,fun h=>False.elim (hT h)⟩
  choose C hC using hex
  obtain ⟨S,hS,hprop⟩:=xing_cofactor_count P r L C (fun p hp=>⟨(hP p hp).1,(hP p hp).2.2.1⟩)
    (fun T hT d hd=>⟨((hC T hT).2 d hd).1,((hC T hT).2 d hd).2.1⟩)
  refine ⟨S,?_,?_⟩
  · rw [hS,←Finset.card_powersetCard]
    calc
      K*(P.powersetCard r).card=∑ T∈P.powersetCard r,K:=by simp [mul_comm]
      _≤_:=Finset.sum_le_sum fun T hT=>(hC T hT).1
  · intro n hn
    obtain ⟨T,hT,d,hd,rfl⟩:=hprop n hn
    have hsub:T⊆P:=(Finset.mem_powersetCard.mp hT).1
    obtain ⟨hd0,hdL,hdU,hdo,hds,hdcop,hx,hz⟩:=(hC T hT).2 d hd
    have htP:∀ p∈T,p.Prime:=fun p hp=>(hP p (hsub hp)).1
    have ht0:0<∏ p∈T,p:=Finset.prod_pos fun p hp=>(htP p hp).pos
    have hto:Odd (∏ p∈T,p):=by
      have ht:∀ p∈T,Odd p:=fun p hp=>(hP p (hsub hp)).2.1
      clear * - ht
      induction T using Finset.induction_on with
      | empty => simp
      | insert p T hpt ih => rw [Finset.prod_insert hpt];exact (ht p (Finset.mem_insert_self _ _)).mul (ih (fun p hp=>ht p (Finset.mem_insert_of_mem hp)))
    have htcop:(∏ p∈T,p).Coprime D:=Nat.coprime_prod_left_iff.mpr (fun p hp=>(hP p (hsub hp)).2.2.2.2)
    refine ⟨mul_pos ht0 hd0,hto.mul hdo,htcop.mul_left hdcop,hx,hz,?_⟩
    intro p hp hn
    rw [Nat.factorization_mul ht0.ne' hd0.ne',Finsupp.add_apply,xing_prime_subset_factorization T htP]
    by_cases hpT:p∈T
    · have hp0:d.factorization p=0:=by
        by_contra hh
        exact (not_le_of_gt (hdL.trans_le (hP p (hsub hpT)).2.2.1)) (Nat.le_of_dvd hd0 (Nat.dvd_of_factorization_pos hh))
      simp [hpT,hp0,(hP p (hsub hpT)).2.2.2.1]
    · have hpd:p∣d:=by
        rcases hp.dvd_mul.mp hn with h|h
        · have hpos:=hp.factorization_pos_of_dvd ht0.ne' h
          rw [xing_prime_subset_factorization T htP] at hpos
          simp [hpT] at hpos
        · exact h
      have hfac:d.factorization p≤1:=by
        by_contra! h
        have hh:=(hp.pow_dvd_iff_le_factorization hd0.ne').mpr (show 2≤d.factorization p by omega)
        exact (Nat.squarefree_iff_prime_squarefree.mp hds p hp) (by simpa [pow_two] using hh)
      simpa [hpT] using And.intro hfac ((Nat.le_of_dvd hd0 hpd).trans hdU)

#print axioms xing_fixed_avoid_product
end Erdos287
