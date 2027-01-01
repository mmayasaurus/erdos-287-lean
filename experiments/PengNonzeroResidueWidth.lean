import PengMultiModSparse
namespace Erdos287
open scoped BigOperators
/-- Separate the nonzero classes' graph capacity from their
physical spacing capacity; both constrain each residue fiber. -/
theorem peng_nonzero_residue_width (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H q r:ℕ) (hq:0<q) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (c:ℕ) (hc:c≠0):
    (A.filter (fun a=>(u+a)%q=c)).card≤min r (H/q+1) := by
  apply le_min
  · exact peng_nonzero_residue_independent A E u q r hq hdiv hsym hcap c hc
  · classical
    let B:=A.filter (fun a=>(u+a)%q=c)
    change B.card≤H/q+1
    by_cases hn:B.Nonempty
    · let m:=B.min' hn
      have hm:m∈B:=Finset.min'_mem _ _
      have hmres:(u+m)%q=c:=(Finset.mem_filter.mp hm).2
      have hmin (a:ℕ) (ha:a∈B):m≤a:=Finset.min'_le _ _ ha
      have hd (a:ℕ) (ha:a∈B):q∣a-m:=by
        have hares:(u+a)%q=c:=(Finset.mem_filter.mp ha).2
        have hmod:u+m≡u+a [MOD q]:=hmres.trans hares.symm
        exact (Nat.modEq_iff_dvd' (hmin a ha)).mp (Nat.ModEq.add_left_cancel' u hmod)
      have hi:Set.InjOn (fun a:ℕ=>(a-m)/q) B:=by
        intro a ha b hb he
        have hda:=Nat.div_mul_cancel (hd a ha)
        have hdb:=Nat.div_mul_cancel (hd b hb)
        change (a-m)/q=(b-m)/q at he
        rw [he] at hda
        have hma:=hmin a ha
        have hmb:=hmin b hb
        omega
      have hs:B.image (fun a=>(a-m)/q)⊆Finset.range (H/q+1):=by
        intro n hn
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          ((Nat.sub_le a m).trans (hmax a (Finset.mem_filter.mp ha).1))))
      have hc:=Finset.card_le_card hs
      rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hc
    · have he:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he]
#print axioms peng_nonzero_residue_width
end Erdos287
