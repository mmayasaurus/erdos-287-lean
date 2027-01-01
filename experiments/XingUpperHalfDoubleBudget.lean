import XingParityWallPoleBarrier
open scoped BigOperators
namespace Erdos287

/-- In an upper-half reserve the single prime is below the left endpoint.
Every prime double in the top two-thirds must therefore be explicitly
removed from the even baseline, if the exact odd grid is to be reached. -/
theorem xing_upper_half_double_required (a M Y p:ℕ) (F:Finset ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hp3:3≤p) (hpY:Y<p)
    (hpa:p<a) (hlo:a≤2*p) (hhi:2*p≤M) (hbound:M<3*p)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n):
    2*p∈F := by
  by_contra hkeep
  have hodd:p∉xingParityBaseline a M F:=by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · have hh: a≤p:=(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
    · have hh: a≤p:=(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
  exact xing_parity_wall_unique_pole a M Y p F ha hY0 hY hp hp3 hpY hlo hhi hbound hkeep hodd hpass

/-- The exception budget must count the whole band of prime doubles;
not merely those divisible by the high dyadic threshold. -/
theorem xing_upper_half_double_budget (a M Y:ℕ) (F P:Finset ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M)
    (hP:∀ p∈P,p.Prime∧3≤p∧Y<p∧p<a∧a≤2*p∧2*p≤M∧M<3*p)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n):
    P.card≤F.card := by
  have hsub:P.image (fun p=>2*p)⊆F:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,h3,hyp,hpa,hlo,hhi,hb⟩:=hP p hp
    exact xing_upper_half_double_required a M Y p F ha hY0 hY hpr h3 hyp hpa hlo hhi hb hpass
  have hc:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective P (fun x y h=>by omega)] at hc

/-- A purely dyadic exception set cannot contain the double of an odd
prime when the dyadic stride is at least four. -/
theorem xing_upper_half_dyadic_impossible (a M Y D p:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hp3:3≤p) (hpY:Y<p)
    (hpa:p<a) (hlo:a≤2*p) (hhi:2*p≤M) (hbound:M<3*p) (hD:4∣D):
    let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
    ¬Nat.lcmUpto M/xingOddLCM Y∣∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n := by
  dsimp
  intro hpass
  have hm:=xing_upper_half_double_required a M Y p _ ha hY0 hY hp hp3 hpY hpa hlo hhi hbound hpass
  have h4:4∣2*p:=hD.trans (Finset.mem_filter.mp hm).2
  rcases hp.eq_two_or_odd with h|h
  · omega
  · omega

#print axioms xing_upper_half_double_required
#print axioms xing_upper_half_double_budget
#print axioms xing_upper_half_dyadic_impossible
end Erdos287
