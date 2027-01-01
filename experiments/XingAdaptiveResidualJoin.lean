import XingExceptionalNeighborBudget
import XingAdaptiveForbiddenSet
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Charge only the exceptional holes outside protected short rows,
not the entire hole set. An already high-compatible seed remains
compatible when its complete protected smooth reserve is restored. -/
theorem xing_adaptive_residual_join (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B A H:Finset ℕ,∀ a b:ℕ,
      0<a→a<2^(3*h-1)→b≤2^(3*h)→2^y≤b →
      B.card+2*H.card≤2^(5*h/2-1) →
      (∀ n∈Finset.Icc b (2^(3*h)),n∈B) →
      let M:ℕ:=2^(3*h)
      let Q:=xingOddLCM (2^y)
      let F:=xingAdaptiveForbidden a M (2^y) J
      let S:=((Finset.Icc (2^(3*h-1)) M).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\((B∪xingNeighborCharge H)∪xingProperContactBad M J)
      (∀ n∈A,0<n∧n≤b) → gapSafe A a b →
      Finset.Icc a b\A⊆F∪H →
      Nat.lcmUpto b/Q∣∑ n∈A,Nat.lcmUpto b/n →
      0<(∑ n∈A∪S,(1:ℚ)/n)-1 →
      (∑ n∈S,(1:ℚ)/n)/4≤(∑ n∈A∪S,(1:ℚ)/n)-1 →
      (∑ n∈A∪S,(1:ℚ)/n)-1≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      ∃ T⊆A∪S,gapSafe ((A∪S)\T) a b ∧ ∑ n∈(A∪S)\T,(1:ℚ)/n=1 := by
  filter_upwards [xing_filled_residual_join k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B A H a b ha hal hb hyb hbudget hB
  dsimp
  let M:ℕ:=2^(3*h)
  let Q:=xingOddLCM (2^y)
  let F:=xingAdaptiveForbidden a M (2^y) J
  let S:=((Finset.Icc (2^(3*h-1)) M).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\((B∪xingNeighborCharge H)∪xingProperContactBad M J)
  intro hA hg hholes hp hpos hlo hhi
  have hcard:(B∪xingNeighborCharge H).card≤2^(5*h/2-1):=(Finset.card_union_le _ _).trans ((Nat.add_le_add_left (xing_neighbor_charge_card H) _).trans hbudget)
  have hS:∀ n∈S,a<n∧n<b∧n-1∈A∧n+1∈A:=by
    intro n hn
    have hm:=Finset.mem_sdiff.mp hn
    obtain ⟨hi,h0,hdiv,hord⟩:=Finset.mem_filter.mp hm.1
    have hI:=Finset.mem_Icc.mp hi
    have hlt:n<b:=by
      by_contra! h
      exact hm.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (hB n (Finset.mem_Icc.mpr ⟨h,hI.2⟩))))
    have hcon:∀ p e j:ℕ,p.Prime→0<e→p^e≤M→0<j→j≤J→n-1≠j*p^e∧n+1≠j*p^e:=by
      intro p e j hpr he hpM hj hjJ
      by_cases h:e=1
      · subst e;simpa using hord p j hpr hj hjJ
      · constructor
        · intro hc
          exact hm.2 (Finset.mem_union_right _ (xing_proper_contact_bad_contains M J n p e j hpr.two_le (by omega) hpM hj hjJ (Or.inr hc)))
        · intro hc
          exact hm.2 (Finset.mem_union_right _ (xing_proper_contact_bad_contains M J n p e j hpr.two_le (by omega) hpM hj hjJ (Or.inl hc)))
    obtain ⟨_,hl,hr⟩:=xing_adaptive_forbidden_protection a M (2^y) J n ha (by positivity) h0 hdiv hcon
    have hch:n∉xingNeighborCharge H:=fun hn=>hm.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hn))
    exact ⟨hal.trans_le hI.1,hlt,xing_exceptional_neighbors_selected A F H a b n (hal.trans_le hI.1) hlt hholes hl hr hch⟩
  exact hs J hJ hJb hJL (B∪xingNeighborCharge H) A a b hyb hcard hA hg hS hp hpos hlo hhi

#print axioms xing_adaptive_residual_join
end Erdos287
