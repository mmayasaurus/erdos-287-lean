import PengTranslatedColorInterval
open scoped BigOperators
namespace Erdos287
/-- A color's total population in an interval of labels of
width H is at most floor(H/2^(c+1))+1; use its least site to
inject into a short quotient interval. -/
theorem peng_translated_color_count (A:Finset ℕ) (u H c:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤H):
    (A.filter (fun a=>(u+a).factorization 2=c)).card≤H/2^(c+1)+1 := by
  classical
  let B:=A.filter (fun a=>(u+a).factorization 2=c)
  by_cases hB:B.Nonempty
  · let m:=B.min' hB
    have hm:m∈B:=B.min'_mem hB
    let v:ℕ:=2^(c+1)
    have hv:0<v:=by dsimp [v];positivity
    have hdiv:∀ a∈B,v∣a-m:=by
      intro a ha
      have hma:m≤a:=B.min'_le _ ha
      rcases eq_or_lt_of_le hma with he|he
      · rw [←he,Nat.sub_self];exact dvd_zero v
      · exact peng_translated_color_spacing u m a c hu
          (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp ha).2 he
    have hi:Set.InjOn (fun a:ℕ=>(a-m)/v) B:=by
      intro a ha b hb he
      have ha':(a-m)/v*v=a-m:=Nat.div_mul_cancel (hdiv a ha)
      have hb':(b-m)/v*v=b-m:=Nat.div_mul_cancel (hdiv b hb)
      have hma:=B.min'_le a ha
      have hmb:=B.min'_le b hb
      change (a-m)/v=(b-m)/v at he
      rw [he] at ha'
      change m≤a at hma
      change m≤b at hmb
      omega
    have hsub:B.image (fun a=>(a-m)/v)⊆Finset.range (H/v+1):=by
      intro n hn
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      exact Nat.div_le_div_right ((Nat.sub_le a m).trans (hmax a (Finset.mem_filter.mp ha).1))
    have hcard:=Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hi,Finset.card_range] at hcard
  · have he:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hB
    simp [←show B=A.filter _ by rfl,he]
#print axioms peng_translated_color_count
end Erdos287
