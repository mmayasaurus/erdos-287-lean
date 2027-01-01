import XingIntervalForbiddenSet
import XingAdaptiveForbiddenSet
open scoped BigOperators
namespace Erdos287
theorem xing_adaptive_subset_interval (a M Y J:ℕ):
    xingAdaptiveForbidden a M Y J⊆xingIntervalForbidden a M Y J:=by
  classical
  intro n hn
  obtain ⟨hi,p,e,K,hp,he,hy,hm,hmax,hK,hKJ,hj,hjp,hsmall,hd⟩:=Finset.mem_filter.mp hn
  let T:=(Finset.Icc 1 K).filter (fun j=>a≤p^e*j∧p^e*j≤M)
  have hc:T.card≤K:=by
    have hh:=Finset.card_filter_le (Finset.Icc 1 K) (fun j=>a≤p^e*j∧p^e*j≤M)
    change T.card≤(Finset.Icc 1 K).card at hh
    rw [Nat.card_Icc] at hh
    omega
  have hmass:(∑ j∈T,Nat.lcmUpto K/j)≤K*Nat.lcmUpto K:=by
    calc
      _≤∑ _j∈T,Nat.lcmUpto K:=Finset.sum_le_sum (fun j _=>Nat.div_le_self _ _)
      _=T.card*Nat.lcmUpto K:=by simp
      _≤K*Nat.lcmUpto K:=Nat.mul_le_mul_right _ hc
  exact Finset.mem_filter.mpr ⟨hi,p,e,K,hp,he,hy,hm,hmax,hK,hKJ,hj,hjp,hmass.trans_lt hsmall,hd⟩

#print axioms xing_adaptive_subset_interval
end Erdos287
