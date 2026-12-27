import NestedDigitToggleSweep
open scoped BigOperators
namespace Erdos287

/-- Starting with a gap-safe pattern, use only full single-digit
menus. Later physical pools cannot reopen earlier constraints.
The carry prefix can be supplied by already passing high rows,
so it is an explicit hypothesis about reachable numerators. -/
theorem protected_nested_digit_repair (n a M:ℕ) (P:Fin n→Finset ℕ)
    (A:Finset ℕ) (w:ℕ→ℕ) (b q:Fin n→ℕ)
    (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hgeo:∀ i,∀ d∈P i,a<d∧d<M∧d%2=0∧d-1∈A∧d+1∈A)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (hb:∀ i,0<b i) (hq:∀ i,0<q i)
    (htri:∀ i j,i<j→∀ d∈P j,(b i*q i)∣w d)
    (hlayer:∀ i,∀ d∈P i,b i∣w d)
    (hprior:∀ i:Fin n,∀ x:ℤ,(∀ j:Fin n,j < i →((b j*q j:ℕ):ℤ)∣x)→(b i:ℤ)∣x)
    (hfull:∀ i,∀ t:ZMod (q i),∃ S⊆P i,
      ∑ d∈S,(↑(w d/b i:ℕ):ZMod (q i))=t):
    ∃ T⊆Finset.univ.biUnion P,
      gapSafe (toggleSites A T) a M ∧
      ∀ i,(b i*q i)∣∑ d∈toggleSites A T,w d := by
  classical
  let z:ℕ→ℤ:=fun d=>if d∈A then -(w d:ℤ) else w d
  have hdiv:∀ i,∀ d∈P i,(b i:ℤ)∣z d:=by
    intro i d hd
    have hh:(b i:ℤ)∣(w d:ℤ):=by exact_mod_cast hlayer i d hd
    by_cases h:d∈A <;> simp [z,h,hh]
  have htri':∀ i j,i<j→∀ d∈P j,((b i*q i:ℕ):ℤ)∣z d:=by
    intro i j hij d hd
    have hh:((b i*q i:ℕ):ℤ)∣(w d:ℤ):=by exact_mod_cast htri i j hij d hd
    by_cases h:d∈A
    · simpa only [z,if_pos h,Int.dvd_neg] using hh
    · simpa only [z,if_neg h] using hh
  have hfull':∀ i,∀ t:ZMod (q i),∃ S⊆P i,
      ∑ d∈S,(↑(z d/(b i:ℤ)):ZMod (q i))=t:=by
    intro i t
    let f:=fun d=>(↑(w d/b i:ℕ):ZMod (q i))
    obtain ⟨S,hS,hs⟩:=signed_toggle_full_coverage (P i) (P i∩A) f Finset.inter_subset_left (hfull i) t
    have he:S\(P i∩A)=S\A:=by
      ext d;have hh:d∈S→d∈P i:=fun hd=>hS hd
      simp;tauto
    have hf:S∩(P i∩A)=S∩A:=by
      ext d;have hh:d∈S→d∈P i:=fun hd=>hS hd
      simp;tauto
    rw [he,hf,←signed_weight_sum S A f] at hs
    refine ⟨S,hS,?_⟩
    rw [←hs]
    apply Finset.sum_congr rfl
    intro d hd
    have hdi: (b i:ℤ)∣(w d:ℤ):=by exact_mod_cast hlayer i d (hS hd)
    by_cases ha:d∈A
    · have he:-(w d:ℤ)/(b i:ℤ)=-((w d:ℤ)/(b i:ℤ)):=Int.neg_ediv_of_dvd hdi
      simp only [z,if_pos ha,he,←Int.natCast_div,Int.cast_neg,Int.cast_natCast,f]
    · simp only [z,if_neg ha,←Int.natCast_div,Int.cast_natCast,f]
  obtain ⟨T,hT,ht⟩:=nested_digit_selection n P z (∑ d∈A,(w d:ℤ)) b q hdis hb hq htri' hdiv hprior hfull'
  have hTgeo:∀ d∈T,a<d∧d<M∧d%2=0∧d-1∈A∧d+1∈A:=by
    intro d hd
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (hT hd)
    exact hgeo i d hi
  obtain ⟨_,hg'⟩:=gap_safe_independent_toggle a M A T hA hg hTgeo
  refine ⟨T,hT,hg',fun i=>?_⟩
  have hh:=ht i
  rw [show (∑ d∈T,z d)=(∑ d∈T\A,(w d:ℤ))-(∑ d∈T∩A,(w d:ℤ)) from signed_weight_sum T A (fun d=>(w d:ℤ)),
    ←toggle_sum_delta A T (fun d=>(w d:ℤ)),←Nat.cast_sum] at hh
  exact_mod_cast hh
#print axioms protected_nested_digit_repair
end Erdos287
