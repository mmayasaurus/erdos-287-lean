import CompactPengGroupPairAggregation
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_pair_diag {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (lam:(Fin k→ℕ)→₀ℝ) (i:Fin k):
    compactOrdinaryPairCount A W L R i i lam=compactOrdinaryPrimeCount A W L R i lam:=by
  unfold compactOrdinaryPairCount compactOrdinaryPrimeCount
  simp only [and_self]

theorem compact_group_second_bound {k G:ℕ} (A:Fin k→ℕ) (group:Fin k→Fin G) (W L R B:ℕ)
    (lam:(Fin k→ℕ)→₀ℝ) (M:ℝ) (hM:0≤M)
    (hcard:∀ g,(univ.filter (fun i=>group i=g)).card=B)
    (hpair:∀ i j,i≠j→group i=group j→compactOrdinaryPairCount A W L R i j lam≤M):
    groupSecondMoment (Ioc L R) (compactCommonWeight A W lam) (compactGroupedCount A group)≤
      groupFirstMoment (Ioc L R) (compactCommonWeight A W lam) (compactGroupedCount A group)+(k:ℝ)*B*M:=by
  rw [compact_second_aggregation,compact_first_aggregation]
  have H(i:Fin k): (∑ j,if group i=group j then compactOrdinaryPairCount A W L R i j lam else 0)≤
    compactOrdinaryPrimeCount A W L R i lam+(B:ℝ)*M:=by
    rw [←Finset.sum_filter]
    have heq:(univ.filter (fun j:Fin k=>group i=group j))=(univ.filter (fun j:Fin k=>group j=group i)):=by ext j;simp [eq_comm]
    rw [heq]
    let s:=univ.filter (fun j:Fin k=>group j=group i)
    have hi:i∈s:=by simp [s]
    rw [← Finset.sum_erase_add _ _ hi,compact_pair_diag]
    have he : (s.erase i).card≤B:=(Finset.card_erase_le).trans_eq (hcard (group i))
    have hsum:(∑ j∈s.erase i,compactOrdinaryPairCount A W L R i j lam)≤(B:ℝ)*M:=by
      calc
        _≤∑ j∈s.erase i,M:=by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hj
          exact hpair i j (Ne.symm hne) (Finset.mem_filter.mp hm).2.symm
        _=((s.erase i).card:ℝ)*M:=by simp
        _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast he) hM
    linarith
  have HH:=Finset.sum_le_sum (s:=univ) (fun i _=>H i)
  rw [sum_add_distrib] at HH
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using HH
#print axioms compact_pair_diag
#print axioms compact_group_second_bound
end
end Erdos287.CompactPole
