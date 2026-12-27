import ParityAverageEnvelope
import HaloChainExact
open scoped BigOperators
namespace Erdos287

private theorem grid_union_le (A B:Finset ℕ):gridMass (A∪B)≤gridMass A+gridMass B:=by
  unfold gridMass
  have h:=Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=fun n:ℕ=>(1:ℚ)/n)
  have hn:0≤∑ n∈A∩B,(1:ℚ)/n:=Finset.sum_nonneg (fun _ _=>by positivity)
  linarith

theorem forced_halo_mass_upper (F:Finset ℕ) (a:ℕ)
    (ha:1<a) (hF:∀ n∈F,a≤n):
    gridMass (forcedHalo F)≤2*gridMass F+
      (F.card:ℚ)/((a:ℚ)*((a:ℚ)-1)):=by
  have hpos:∀ n∈F,2≤n:=fun n hn=>by have :=hF n hn;omega
  have hhalo:forcedHalo F=omissionHalo F:=by simp [forcedHalo,omissionHalo,Finset.union_comm]
  rw [hhalo,gridMass,halo_chain_weight F hpos]
  have hsub:haloStarts F⊆F:=Finset.filter_subset _ _
  have hbound:∑ n∈haloStarts F,(1:ℚ)/(n-1:ℕ)≤∑ n∈F,(1:ℚ)/(n-1:ℕ):=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have hterms:∀ n∈F,(1:ℚ)/(n+1:ℕ)+1/(n-1:ℕ)≤2*(1/(n:ℚ))+
      1/((a:ℚ)*((a:ℚ)-1)):=by
    intro n hn
    have hnpos:1<n:=by have :=hF n hn;omega
    have hna:(a:ℚ)≤n:=by exact_mod_cast hF n hn
    have ha1:(1:ℚ)<a:=by exact_mod_cast ha
    have hn1:(1:ℚ)<n:=by exact_mod_cast hnpos
    have hd:(0:ℚ)<(n:ℚ)-1:=by linarith
    have hden:(0:ℚ)<(a:ℚ)*((a:ℚ)-1):=mul_pos (by linarith) (by linarith)
    have hrel:(a:ℚ)*((a:ℚ)-1)≤(n:ℚ)*((n:ℚ)-1):=
      mul_le_mul hna (by linarith) (by linarith) (by linarith)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have h₁:(1:ℚ)/((n:ℚ)+1)≤1/n:=one_div_le_one_div_of_le (by linarith) (by linarith)
    have h₂:(1:ℚ)/((n:ℚ)-1)=1/n+1/((n:ℚ)*((n:ℚ)-1)):=by
      field_simp;ring
    have h₃:(1:ℚ)/((n:ℚ)*((n:ℚ)-1))≤1/((a:ℚ)*((a:ℚ)-1)):=
      one_div_le_one_div_of_le hden hrel
    linarith
  have hs:=Finset.sum_le_sum hterms
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hs
  unfold gridMass
  rw [show (F.card:ℚ)/((a:ℚ)*((a:ℚ)-1))=(F.card:ℚ)*(1/((a:ℚ)*((a:ℚ)-1))) by ring]
  linarith

/-- An arbitrary compatible frozen assignment has a gap-safe extension
of mass at most half the full plus frozen mass, with explicit boundary
and halo correction. The high assignment need not have sparse support. -/
theorem parity_average_mass_bracket (S F:Finset ℕ) (a M:ℕ)
    (ha:1<a) (hab:a≤M) (hS:S⊆Finset.Icc a M) (hSF:Disjoint S F)
    (hF:∀ n∈F,a<n∧n<M) (hsep:∀ n∈F,n+1∉F):
    ∃ X, gapSafe X a M ∧ S⊆X ∧ X⊆Finset.Icc a M\F ∧
      gridMass X≤(gridMass (Finset.Icc a M)+gridMass (S∪F))/2+
        (1/(a:ℚ)+1/(M:ℚ)+(F.card:ℚ)/((a:ℚ)*((a:ℚ)-1)))/2:=by
  have hsum:=parity_extend_sum S F a M hS hab hSF hF hsep
  have hFsub:F⊆Finset.Icc a M:=fun n hn=>Finset.mem_Icc.mpr ⟨(hF n hn).1.le,(hF n hn).2.le⟩
  have hdiff:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hFsub
  change gridMass (Finset.Icc a M\F)+gridMass F=gridMass (Finset.Icc a M) at hdiff
  have hhalo:=forced_halo_mass_upper F a ha (fun n hn=>(hF n hn).1.le)
  have hfixed:=grid_union_le (S∪{a,M}) (forcedHalo F)
  have hfixed':=grid_union_le S {a,M}
  have hend:gridMass ({a,M}:Finset ℕ)≤1/(a:ℚ)+1/(M:ℚ):=by
    by_cases h:a=M
    · subst M; simp [gridMass]
    · simp [gridMass,h]
  have hmark:gridMass (S∪F)=gridMass S+gridMass F:=Finset.sum_union hSF
  have hfixed'':gridMass (parityFixed S F a M)≤gridMass S+1/(a:ℚ)+1/(M:ℚ)+
      2*gridMass F+(F.card:ℚ)/((a:ℚ)*((a:ℚ)-1)):=by
    unfold parityFixed
    linarith
  let T:ℚ:=(gridMass (Finset.Icc a M)+gridMass (S∪F))/2+
        (1/(a:ℚ)+1/(M:ℚ)+(F.card:ℚ)/((a:ℚ)*((a:ℚ)-1)))/2
  have hchoice:gridMass (parityExtend S F a M 0)≤T∨gridMass (parityExtend S F a M 1)≤T:=by
    dsimp [T];rw [hmark];by_contra! h;linarith [h.1,h.2]
  rcases hchoice with h|h
  · obtain ⟨hg,hs,hsub⟩:=parity_extend_valid S F a M 0 hS hab hSF hF hsep (by decide)
    exact ⟨_,hg,hs,hsub,h⟩
  · obtain ⟨hg,hs,hsub⟩:=parity_extend_valid S F a M 1 hS hab hSF hF hsep (by decide)
    exact ⟨_,hg,hs,hsub,h⟩

#print axioms forced_halo_mass_upper
#print axioms parity_average_mass_bracket
end Erdos287
