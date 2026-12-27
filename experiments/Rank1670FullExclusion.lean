import Rank1670CountBounds
import AffineQuota1598

open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rank1670Holes:Finset ℕ:={37,41,43,47,53,59,61,67}
def rank1670Anchors:Finset ℕ:={16,36,38,40,42,44,46,48,52,54,58,60,62,66,68,70}
theorem rank1670_full_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 16 70)
    (hg:gapSafe S 16 70) (hm:gridMass S=1):False:=by
  classical
  have hA:∀ n∈S,0<n∧n≤70:=by
    intro n hn;have :=Finset.mem_Icc.mp (hS hn);omega
  have hden:(gridMass S).den∣1:=by rw [hm];decide
  have hO:∀ p∈rank1670Holes,p∉S:=by
    intro p hp h
    have hh:∀ p∈rank1670Holes,p.Prime∧37≤p:=by decide +kernel
    obtain ⟨hprime,hp35⟩:=hh p hp
    have hocc:=actual_positive_occupancy_lower S 70 p 1 1 1 hprime (by decide) hA
      (by simp;omega) hden (by decide) (by simp;omega) ⟨p,h,by simp⟩
    have hsub:maxPowerCofactors S p 1⊆({1}:Finset ℕ):=by
      intro j hj
      have he:=hA _ ((max_power_cofactor_carrier S p 1 j hprime).mp hj)
      simp only [pow_one] at he
      simp
      by_contra hne
      have hj2:2≤j:=by
        by_contra! hlt
        have :j=0:=by omega
        simp [this] at he
      nlinarith [Nat.mul_le_mul_left p hj2]
    have hc:=Finset.card_le_card hsub
    simp at hc
    omega
  have hAnchor:rank1670Anchors⊆S:=by
    intro n hn
    have hclass:∀ n∈rank1670Anchors,n=16∨n=70∨n+1∈rank1670Holes∨n-1∈rank1670Holes:=by decide +kernel
    have hb:∀ n∈rank1670Anchors,16≤n∧n≤70:=by decide
    obtain ⟨hl,hu⟩:=hb n hn
    rcases hclass n hn with rfl|rfl|h|h
    · exact hg.1
    · exact hg.2.1
    · have hx:∀ p∈rank1670Holes,p<70:=by decide
      have hlt:n<70:=by
        have :=hx _ h
        omega
      exact (hg.2.2 n hl hlt).resolve_right (hO _ h)
    · have hx:∀ p∈rank1670Holes,16<p:=by decide
      have hlt:16<n:=by
        have :=hx _ h
        omega
      have hc:=hg.2.2 (n-1) (by omega) (by omega)
      rw [show n-1+1=n by omega] at hc
      exact hc.resolve_left (hO _ h)
  let U:=rank1670U
  let T:=U\S
  have hT:T⊆U:=Finset.sdiff_subset
  have hTI:∀ n∈T,n+1∉T:=by
    intro n hn hn'
    have hh:∀ d∈U,16≤d∧d<70:=by decide +kernel
    obtain ⟨hl,hu⟩:=hh n (hT hn)
    rcases hg.2.2 n hl hu with h|h
    · exact (Finset.mem_sdiff.mp hn).2 h
    · exact (Finset.mem_sdiff.mp hn').2 h
  have hclear:(∑ n∈S,rank1670D/n)=rank1670D:=by
    have he:(∑ n∈S,((rank1670D/n:ℕ):ℚ))=(rank1670D:ℚ)*gridMass S:=by
      unfold gridMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hd':∀ n∈Finset.Icc 16 70,n∣rank1670D:=by decide +kernel
      have hmul:((rank1670D/n:ℕ):ℚ)*n=rank1670D:=by exact_mod_cast Nat.div_mul_cancel (hd' n (hS hn))
      have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
      field_simp
      linarith
    rw [hm,mul_one,←Nat.cast_sum] at he
    exact_mod_cast he
  have hpart: S∪T=Finset.Icc 16 70\rank1670Holes:=by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_union.mp hn with hh|hh
      · exact Finset.mem_sdiff.mpr ⟨hS hh,fun hp=>hO n hp hh⟩
      · have hc:∀ n∈U,n∈Finset.Icc 16 70\rank1670Holes:=by decide +kernel
        exact hc n (hT hh)
    · intro hn
      obtain ⟨hI,hno⟩:=Finset.mem_sdiff.mp hn
      by_cases hh:n∈S
      · exact Finset.mem_union_left _ hh
      · have hc:∀ n∈Finset.Icc 16 70,n∈rank1670Anchors∨n∈rank1670Holes∨n∈U:=by decide +kernel
        rcases hc n hI with ha|hH|hu
        · exact False.elim (hh (hAnchor ha))
        · exact False.elim (hno hH)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu,hh⟩)
  have hd:Disjoint S T:=Finset.disjoint_left.mpr (fun n hn ht=>(Finset.mem_sdiff.mp ht).2 hn)
  have hh: (∑ n∈Finset.Icc 16 70\rank1670Holes,rank1670D/n) =
      (rank1670D+rank1670Target.toNat):=by decide +kernel
  rw [←hpart,Finset.sum_union hd,hclear] at hh
  have htarget:(∑ n∈T,((rank1670D/n:ℕ):ℤ))=rank1670Target:=by
    have he:∑ n∈T,rank1670D/n=rank1670Target.toNat:=by omega
    rw [←Nat.cast_sum,he]
    decide
  obtain ⟨x,hx,he⟩:=independent_pack U T hT hTI
  have hmass:(∑ j:Fin T.card,rank1670Weight (x j))=rank1670Target:=by
    rw [←htarget]
    conv_rhs => rw [←he]
    unfold sites
    rw [Finset.sum_image (fun i _ j _ h=>(pack_strict U T.card x hx).injective h)]
    apply Finset.sum_congr rfl
    intro j hj
    unfold rank1670Weight
    have hp:∀ d∈U,1≤d:=by decide +kernel
    rw [max_eq_right (hp _ (hx.1 j))]
  rcases rank1670_only_counts T.card x hx hmass with hc|hc|hc|hc|hc|hc
  · revert x hx hmass
    rw [hc]
    intro x hx _ hmass
    exact rank1670_exclude9 x hx hmass
  · revert x hx hmass
    rw [hc]
    intro x hx _ hmass
    exact rank1670_exclude10 x hx hmass
  · revert x hx hmass
    rw [hc]
    intro x hx _ hmass
    exact rank1670_exclude11 x hx hmass
  · revert x hx hmass
    rw [hc]
    intro x hx _ hmass
    exact rank1670_exclude12 x hx hmass
  · revert x hx hmass
    rw [hc]
    intro x hx _ hmass
    exact rank1670_exclude13 x hx hmass
  · revert x hx hmass
    rw [hc]
    intro x hx _ hmass
    exact rank1670_exclude14 x hx hmass
#print axioms rank1670_full_exclusion
end Erdos287
