import PengCompositeWidthTail
namespace Erdos287
open scoped BigOperators
/-- Exploit the simultaneous large-modulus tail. Unlike a single
divisibility-color bound, this uses several small moduli jointly. -/
theorem peng_multi_mod_width_refined (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r:ℕ) (Q:Finset ℕ) (hq:∀ q∈Q,0<q)
    (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤H/(Q.lcm id)+1+∑ q∈Q,(q-1)*min r (H/q+1) := by
  classical
  let L:=Q.lcm id
  have hL:0<L:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun q hq'=> (hq q hq').ne'))
  let B:=A.filter (fun a=>∀ q∈Q,q∣u+a)
  have h:=peng_common_divisibility_width_lower A E u H r Q hq hmax hdiv hsym hcap
  change A.card≤B.card+∑ q∈Q,(q-1)*min r (H/q+1) at h
  have hB (a:ℕ) (ha:a∈B):L∣u+a:=Finset.lcm_dvd_iff.mpr (Finset.mem_filter.mp ha).2
  have hbound:B.card≤H/L+1:=by
    by_cases hn:B.Nonempty
    · let m:=B.min' hn
      have hm:m∈B:=Finset.min'_mem _ _
      have hmin (a:ℕ) (ha:a∈B):m≤a:=Finset.min'_le _ _ ha
      have hd (a:ℕ) (ha:a∈B):L∣a-m:=by
        rw [show a-m=(u+a)-(u+m) by omega]
        exact Nat.dvd_sub (hB a ha) (hB m hm)
      have hi:Set.InjOn (fun a:ℕ=>(a-m)/L) B:=by
        intro a ha b hb he
        have hda:=Nat.div_mul_cancel (hd a ha)
        have hdb:=Nat.div_mul_cancel (hd b hb)
        change (a-m)/L=(b-m)/L at he
        rw [he] at hda
        have hma:=hmin a ha
        have hmb:=hmin b hb
        omega
      have hs:B.image (fun a=>(a-m)/L)⊆Finset.range (H/L+1):=by
        intro n hn
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          ((Nat.sub_le a m).trans (hmax a (Finset.mem_filter.mp ha).1))))
      have hc:=Finset.card_le_card hs
      rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hc
    · have he:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he]
  change A.card≤H/L+1+∑ q∈Q,(q-1)*min r (H/q+1)
  omega
#print axioms peng_multi_mod_width_refined
end Erdos287
