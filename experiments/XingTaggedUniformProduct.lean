import XingTaggedProductCount
import XingCofactorPlacement
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

theorem xing_tagged_uniform_product (P:Finset ℕ) (r L U q X Z A l t H K W:ℕ)
    (hq:q.Prime) (hq3:3≤q) (hA:0<A) (hX:0<X) (hXZ:X≤Z) (hLU:L≤U)
    (hl:K<l) (ht:K<t) (hlo:Odd l) (hto:Odd t) (hlt:l.Coprime t)
    (hAl:A.Coprime l) (hAt:A.Coprime t)
    (hP:∀ p∈P,p.Prime∧Odd p∧p≠q∧L≤p∧p≤U∧p.Coprime l∧p.Coprime t)
    (hlow:Z<L^r*L) (hwidth:U^r*(2*(l*t)*(H+1)+2)≤Z-X)
    (hcount:(W:ℝ)+L.sqrt+1≤(5:ℝ)*H/12):
    ∃ S:Finset ℕ,W*P.card.choose r≤S.card ∧
      ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z ∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤U)∧l∣A*n-1∧t∣A*n+1 := by
  classical
  have hex:∀ T:Finset ℕ,∃ C:Finset ℕ,T∈P.powersetCard r→W≤C.card ∧
      ∀ d∈C,0<d∧d<L∧d≤U∧Odd d∧Squarefree d∧¬q∣d∧
        X≤(∏ p∈T,p)*d∧(∏ p∈T,p)*d≤Z∧l∣A*((∏ p∈T,p)*d)-1∧t∣A*((∏ p∈T,p)*d)+1 := by
    intro T
    by_cases hT:T∈P.powersetCard r
    · obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hT
      let B:=∏ p∈T,p
      have hB:0<B:=Finset.prod_pos fun p hp=>(hP p (hsub hp)).1.pos
      have hloB:L^r≤B:=by dsimp [B];rw [←hcard,←Finset.prod_const];exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.1
      have hhiB:B≤U^r:=by dsimp [B];rw [←hcard,←Finset.prod_const];exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.2.1
      have hbl:B.Coprime l:=Nat.coprime_prod_left_iff.mpr (fun p hp=>(hP p (hsub hp)).2.2.2.2.2.1)
      have hbt:B.Coprime t:=Nat.coprime_prod_left_iff.mpr (fun p hp=>(hP p (hsub hp)).2.2.2.2.2.2)
      let u:=(X+B-1)/B
      let v:=Z/B
      obtain ⟨hu,hplace,hw⟩:=xing_cofactor_placement X Z B hB hX hXZ
      change 0<u at hu
      change (∀ d∈Finset.Icc u v,X≤B*d∧B*d≤Z) at hplace
      change Z-X≤B*(v-u+2) at hw
      have hvL:v<L:=(Nat.div_lt_iff_lt_mul hB).mpr (by simpa [v,mul_comm] using hlow.trans_le (Nat.mul_le_mul_right L hloB))
      have hwidth':2*(l*t)*(H+1)+2≤v-u+2:=Nat.le_of_mul_le_mul_left (((Nat.mul_le_mul_right _ hhiB).trans hwidth).trans hw) hB
      have hUV:u+2*(l*t)*(H+1)≤v:=by
        have hl0:0<l:=by omega
        have ht0:0<t:=by omega
        have hh:0<2*(l*t)*(H+1):=by positivity
        omega
      obtain ⟨C,hC,hprop⟩:=xing_tagged_qfree_cofactor_supply (A*B) l t u v H K q hq hq3 (mul_pos hA hB) hl ht hlo hto hlt (hAl.mul_left hbl) (hAt.mul_left hbt) hu hUV
      have hsq:v.sqrt≤L.sqrt:=Nat.sqrt_le_sqrt hvL.le
      have hsqR:(v.sqrt:ℝ)≤L.sqrt:=by exact_mod_cast hsq
      have hW:(W:ℝ)≤C.card:=by linarith
      refine ⟨C,fun _=>⟨by exact_mod_cast hW,?_⟩⟩
      intro d hd
      obtain ⟨hdu,hdv,hdo,hds,hdq,_,hcl,hct,_⟩:=hprop d hd
      obtain ⟨hX',hZ'⟩:=hplace d (Finset.mem_Icc.mpr ⟨hdu,hdv⟩)
      refine ⟨hu.trans_le hdu,hdv.trans_lt hvL,(hdv.trans hvL.le).trans hLU,hdo,hds,hdq,hX',hZ',?_,?_⟩
      · simpa [B,mul_assoc] using hcl
      · simpa [B,mul_assoc] using hct
    · exact ⟨∅,fun h=>False.elim (hT h)⟩
  choose C hC using hex
  obtain ⟨S,hS,hprop⟩:=xing_tagged_product_join P r L U q X Z A l t C hq
    (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1,(hP p hp).2.2.2.1,(hP p hp).2.2.2.2.1⟩)
    (fun T hT=>(hC T hT).2)
  refine ⟨S,?_,hprop⟩
  rw [hS,←Finset.card_powersetCard]
  calc
    W*(P.powersetCard r).card=∑ T∈P.powersetCard r,W:=by simp [mul_comm]
    _≤_:=Finset.sum_le_sum fun T hT=>(hC T hT).1
#print axioms xing_tagged_uniform_product
end Erdos287
