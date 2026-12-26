import PeeledActualHighRows
import MixedSCCMassStep
open scoped BigOperators
namespace Erdos287

/-- The fixed-tolerance theorem controls actual denominator changes
    after peeling tall rows, not just the cofactor count. Other
    high rows may be counted in full. -/
theorem actual_peeled_sparsity (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M B:ℕ,0<M→B=Nat.log 2 M→B0≤B→
      ∀ (T S P:Finset ℕ) (A N:ℕ→Finset ℕ),
      (∀ p∈T,p.Prime ∧ p≤M ∧ M<p*p ∧ 2^(B/(48*Q+2))≤M/p)→
      (∀ p∈S,p.Prime ∧ p≤M ∧ M/p<2^(B/(48*Q+2)))→
      (∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M)→
      (∀ d∈P,M^11<d^20)→
      (∀ p∈T,∀ j∈A p,0<j ∧ j≤M/p ∧ j.Coprime p)→
      (∀ p∈T,∀ j∈N p,0<j ∧ j≤M/p ∧ j.Coprime p)→
      (∀ p∈T,(∑ j∈A p,(j:ZMod p)⁻¹)=(∑ j∈N p,(j:ZMod p)⁻¹))→
      ∃ J K:ℕ→Finset ℕ,
      (∀ p∈T,J p⊆A p ∧ K p⊆N p ∧
        (∑ j∈A p\J p,(j:ZMod p)⁻¹)=0 ∧
        (∑ j∈N p\K p,(j:ZMod p)⁻¹)=0 ∧
        (∑ j∈J p,(j:ZMod p)⁻¹)=(∑ j∈K p,(j:ZMod p)⁻¹)) ∧
      ∀ F:Finset ℕ,
        F⊆(T.biUnion (fun p=>(J p∪K p).image (fun j=>p*j))) ∪
        (S.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))) ∪
        (P.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))) →
        (Q:ℝ)*(F.card:ℝ)≤4*M := by
  obtain ⟨B0,hB0⟩ := fixed_tolerance_high_rows Q hQ
  refine ⟨B0,?_⟩
  intro M B hM hB hb T S P A N hT hS hP hp hA hN hz
  obtain ⟨J,K,hJK⟩ := peel_inverse_row_family T A N hz
  refine ⟨J,K,fun p hp=>?_,?_⟩
  · exact ⟨(hJK p hp).1,(hJK p hp).2.1,(hJK p hp).2.2.1,
      (hJK p hp).2.2.2.1,(hJK p hp).2.2.2.2.1⟩
  · intro F hF
    have h := hB0 M B hM hB hb T S P J K hT hS hP hp
      (fun p hp j hj=>hA p hp j ((hJK p hp).1 hj))
      (fun p hp j hj=>hN p hp j ((hJK p hp).2.1 hj))
      (fun p hp=>(hJK p hp).2.2.2.2.2.1)
      (fun p hp=>(hJK p hp).2.2.2.2.2.2)
    have hc := peeled_site_count T S P J K M F hF
    have hc' : (F.card:ℝ)≤(∑ p∈T,((J p).card:ℝ))+(∑ p∈T,((K p).card:ℝ))+
      (∑ p∈S,((M/p:ℕ):ℝ))+(∑ p∈P,((M/p:ℕ):ℝ)) := by exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_left hc' (by positivity)).trans h

/-- Convert a bound on changed sites to a bound on actual mass.
    If a≥δM, the resulting jump is at most 4/(Qδ). -/
theorem peeled_mass_step (A B F:Finset ℕ) (a M Q:ℕ) (δ:ℝ)
    (ha:0<a) (hM:0<M) (hQ:0<Q) (hδ:0<δ)
    (hA:∀ n∈A,a≤n) (hB:∀ n∈B,a≤n)
    (haM:δ*(M:ℝ)≤a) (hF:(Q:ℝ)*(F.card:ℝ)≤4*M) :
    (Q:ℝ)*δ*|(∑ n∈mixedMask A B F,(1:ℝ)/n)-(∑ n∈A,(1:ℝ)/n)|≤4 := by
  have hm := mixed_mass_step_bound A B F a ha hA hB
  have hm' : |(∑ n∈mixedMask A B F,(1:ℝ)/n)-(∑ n∈A,(1:ℝ)/n)|≤(F.card:ℝ)/a := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at hh
    exact hh
  let D := |(∑ n∈mixedMask A B F,(1:ℝ)/n)-(∑ n∈A,(1:ℝ)/n)|
  have hD : 0≤D := abs_nonneg _
  have hd := (le_div_iff₀ (by exact_mod_cast ha : (0:ℝ)<a)).mp hm'
  have hmul := mul_le_mul_of_nonneg_left hd (show 0≤(Q:ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_right haM (show 0≤(Q:ℝ)*D by positivity)
  have hMpos : (0:ℝ)<M := by exact_mod_cast hM
  apply le_of_mul_le_mul_right _ hMpos
  change (Q:ℝ)*δ*D*M≤4*M
  nlinarith

#print axioms actual_peeled_sparsity
#print axioms peeled_mass_step
end Erdos287
