import FixedToleranceHighRows
import PureZeroPeeling
open scoped BigOperators
namespace Erdos287

/-- Simultaneously select zero-free signed cofactors for each
    ordinary prime row. The pure removed subsets remain neutral. -/
theorem peel_inverse_row_family (T:Finset ℕ) (P N:ℕ→Finset ℕ)
    (hz:∀ p∈T,(∑ j∈P p,(j:ZMod p)⁻¹)=(∑ j∈N p,(j:ZMod p)⁻¹)) :
    ∃ J K:ℕ→Finset ℕ,∀ p∈T,
      J p⊆P p ∧ K p⊆N p ∧
      (∑ j∈P p\J p,(j:ZMod p)⁻¹)=0 ∧
      (∑ j∈N p\K p,(j:ZMod p)⁻¹)=0 ∧
      (∑ j∈J p,(j:ZMod p)⁻¹)=(∑ j∈K p,(j:ZMod p)⁻¹) ∧
      (∀ A⊆J p,A.Nonempty→(∑ j∈A,(j:ZMod p)⁻¹)≠0) ∧
      (∀ A⊆K p,A.Nonempty→(∑ j∈A,(j:ZMod p)⁻¹)≠0) := by
  classical
  have h : ∀ p:ℕ,∃ J K:Finset ℕ,p∈T→
      J⊆P p ∧ K⊆N p ∧
      (∑ j∈P p\J,(j:ZMod p)⁻¹)=0 ∧
      (∑ j∈N p\K,(j:ZMod p)⁻¹)=0 ∧
      (∑ j∈J,(j:ZMod p)⁻¹)=(∑ j∈K,(j:ZMod p)⁻¹) ∧
      (∀ A⊆J,A.Nonempty→(∑ j∈A,(j:ZMod p)⁻¹)≠0) ∧
      (∀ A⊆K,A.Nonempty→(∑ j∈A,(j:ZMod p)⁻¹)≠0) := by
    intro p
    by_cases hp:p∈T
    · obtain ⟨J,hJ,K,hK,hJ0,hK0,hres,hJf,hKf⟩ :=
        signed_pure_zero_peeling (P p) (N p) (fun j=>(j:ZMod p)⁻¹) (hz p hp)
      exact ⟨J,K,fun _=>⟨hJ,hK,hJ0,hK0,hres,hJf,hKf⟩⟩
    · exact ⟨∅,∅,fun h=>False.elim (hp h)⟩
  choose J K hJK using h
  exact ⟨J,K,fun p hp=>hJK p hp⟩

/-- The actual denominator sites represented by peeled cofactor
    sets retain the bound on their number. -/
theorem peeled_site_count (T S P:Finset ℕ) (J K:ℕ→Finset ℕ) (M:ℕ)
    (F:Finset ℕ)
    (hF:F⊆(T.biUnion (fun p=>(J p∪K p).image (fun j=>p*j))) ∪
      (S.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))) ∪
      (P.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j)))) :
    F.card≤(∑ p∈T,(J p).card)+(∑ p∈T,(K p).card)+(∑ p∈S,M/p)+(∑ p∈P,M/p) := by
  classical
  have hT : (T.biUnion (fun p=>(J p∪K p).image (fun j=>p*j))).card≤
      ∑ p∈T,((J p).card+(K p).card) := calc
    _≤∑ p∈T,((J p∪K p).image (fun j=>p*j)).card := Finset.card_biUnion_le
    _≤∑ p∈T,(J p∪K p).card := Finset.sum_le_sum (fun p hp=>Finset.card_image_le)
    _≤_ := Finset.sum_le_sum (fun p hp=>Finset.card_union_le _ _)
  rw [Finset.sum_add_distrib] at hT
  have hHeight (U:Finset ℕ) :
      (U.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))).card≤∑ p∈U,M/p := calc
    _≤∑ p∈U,((Finset.Icc 1 (M/p)).image (fun j=>p*j)).card := Finset.card_biUnion_le
    _≤∑ p∈U,(Finset.Icc 1 (M/p)).card := Finset.sum_le_sum (fun p hp=>Finset.card_image_le)
    _=_ := by simp [Nat.card_Icc]
  have h := Finset.card_le_card hF
  have h1 := Finset.card_union_le
    ((T.biUnion (fun p=>(J p∪K p).image (fun j=>p*j))) ∪
      (S.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))))
    (P.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j)))
  have h2 := Finset.card_union_le
    (T.biUnion (fun p=>(J p∪K p).image (fun j=>p*j)))
    (S.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j)))
  have hs := hHeight S
  have hp := hHeight P
  omega

#print axioms peel_inverse_row_family
#print axioms peeled_site_count
end Erdos287
