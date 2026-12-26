import SafeEvenBaseline
import HighRowsDisjoint
open scoped BigOperators
namespace Erdos287

/-- A concrete exact high mask plus a polynomial-size shared
reserve permit interpolation of the mass while clearing every
watched prime. The mass bracket and large-digit capacity
hypotheses are stated explicitly. -/
theorem sieved_mass_target (P I F:Finset ℕ) (h:ℕ→ℕ) (a M B:ℕ) (z:ℚ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hwide:2*a<M)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ p≤B)
    (hF:F⊆highCarrierSupport I P (fun p=>p^h p))
    (hsep:separatedHoles F) (haF:a∉F) (hMF:M∉F)
    (hpass:∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F,Nat.lcmUpto M/n)
    (hbudget:∀ p∈P,∀ (j:ℕ), (0<j)→(j<h p) →
      ∃ X:ℕ,a+p^j*p*X<M ∧
      ((2*(∑ q∈P,(h q-1))+1+∑ q∈P.erase p,2*(M/(p^j*q^h q)+1):ℕ):ℚ)
        ≤(X:ℚ)/((P.erase p).card+1:ℕ)-(2:ℚ)^(P.erase p).card)
    (hhi:z+((∑ p∈P,(h p-1):ℕ):ℚ)/a≤∑ d∈I\F,(1:ℚ)/d)
    (hlo:(∑ d∈I\(I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)),(1:ℚ)/d)
      + ((3*((highCarrierSupport I P (fun p=>p^h p)).card+
        (2*(∑ p∈P,(h p-1))+1)*B*∑ p∈P,(h p-1)) :ℕ):ℚ)/a≤z) :
    ∃ S⊆I,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      |(∑ d∈S,(1:ℚ)/d)-z|≤(((∑ p∈P,(h p-1):ℕ)+1:ℕ):ℚ)/a := by
  classical
  let H:=highCarrierSupport I P (fun p=>p^h p)
  let J:=∑ p∈P,(h p-1)
  obtain ⟨Pool,R,hR,hdis,hpool⟩:=preallocated_actual_digit_pool P I F h a M B hI ha hp hF hbudget
  let U:=safeEvenBaseline I H R a M
  let V:=I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)
  have hFI:F⊆I:=by
    intro n hn
    obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp (hF hn)
    exact (Finset.mem_filter.mp hnp).1
  have hFR:Disjoint F R:=hdis.symm.mono_left hF
  obtain ⟨hU,haU,hMU,hsepU,hU0⟩:=safe_even_baseline_properties I H R F a M hF
  have hUw:∀ p∈P,∀ n∈U,p^(Nat.log p M-(h p-1))∣Nat.lcmUpto M/n:=by
    intro p hpP n hn
    have hnI:n∈I:=(Finset.mem_sdiff.mp (hU hn)).1
    rw [hI] at hnI
    have hpos:0<n ∧ n≤M:=⟨ha.trans_le (Finset.mem_Icc.mp hnI).1,(Finset.mem_Icc.mp hnI).2⟩
    have hnd:¬p^h p∣n:=fun hd=>(hU0 n hn).1 (Finset.mem_biUnion.mpr ⟨p,hpP,Finset.mem_filter.mpr ⟨by rw [hI];exact hnI,hd⟩⟩)
    rw [show Nat.log p M-(h p-1)=Nat.log p M-h p+1 by have hh:=hp p hpP;omega]
    exact off_high_row_weight_dvd M p (h p) n (hp p hpP).1 (hp p hpP).2.1 (hp p hpP).2.2.1 hpos hnd
  have hUI:U⊆V:=Finset.filter_subset _ _
  have hcnt:(V\U).card≤3*(H.card+R.card):=safe_even_baseline_loss_count I H R a M
  have hsubset:I\(F∪U)⊆I\U:=by intro n hn;exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hn).1,fun hu=>(Finset.mem_sdiff.mp hn).2 (Finset.mem_union_right _ hu)⟩
  have hmass:(∑ d∈I\U,(1:ℚ)/d)=(∑ d∈I\V,(1:ℚ)/d)+(∑ d∈V\U,(1:ℚ)/d):=by
    have hsub:I\V⊆I\U:=fun n hn=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hn).1,fun hh=>(Finset.mem_sdiff.mp hn).2 (hUI hh)⟩
    have hh:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hsub
    have he:(I\U)\(I\V)=V\U:=by
      ext d
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro hd;exact ⟨⟨(Finset.mem_filter.mp hd.1).1,hd.2⟩,fun h=>h.2 hd.1⟩
    rw [he] at hh
    linarith
  have hmassle:(∑ d∈V\U,(1:ℚ)/d)≤((3*(H.card+R.card):ℕ):ℚ)/a:=by
    have hh:=sparse_mask_mass_loss (V\U) ∅ a (3*(H.card+R.card)) ha
      (fun d hd=>by have hh: d∈I:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1;rw [hI] at hh;exact (Finset.mem_Icc.mp hh).1)
      (Finset.empty_subset _) (by simpa using hcnt)
    simpa using hh.2
  have hlo':(∑ d∈I\(F∪U),(1:ℚ)/d)≤z:=by
    have h1:=Finset.sum_le_sum_of_subset_of_nonneg hsubset (f:=fun d:ℕ=>(1:ℚ)/d) (fun d hd _=>by positivity)
    have h2:((3*(H.card+R.card):ℕ):ℚ)/a≤((3*(H.card+(2*J+1)*B*J):ℕ):ℚ)/a:=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 3 (Nat.add_le_add_left hR H.card)) (by positivity)
    rw [hmass] at h1
    linarith
  exact protected_baseline_mass_target P I F R U h a M Pool z hI ha hwide
    (fun p hpP=>⟨(hp p hpP).1,(hp p hpP).2.1,(hp p hpP).2.2.1⟩)
    hFR hFI hsep haF hMF hpass hU haU hMU hsepU (fun n hn=>(hU0 n hn).2) hUw hpool hhi hlo'
#print axioms sieved_mass_target
end Erdos287
