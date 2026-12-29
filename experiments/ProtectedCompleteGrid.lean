import PairChoiceArithmetic
import SharpGridMerge
open scoped BigOperators
namespace Erdos287

/-- Two classes of independent pair choices with constant rational
increments produce a complete exact central run while preserving
all high-prime constraints already satisfied by the starting mask. -/
theorem protected_pair_two_grid (A P:Finset ℕ) (E1 E2:Finset (ℕ×ℕ))
    (M B a:ℕ) (hB:B ≤ M) (ha:0 <a)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ z∈E1∪E2,z.1∈safeEvenReserve P A a M∧z.2∈safeEvenReserve P A a M)
    (hdis:(↑(E1∪E2):Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)))
    (h12:Disjoint E1 E2)
    (u v x y t : ℤ) (hu:0 <u) (hv:0 <v) (hbez:u*x+v*y=1)
    (h1:v-1  ≤  (E1.card:ℤ)) (h2:u-1  ≤  (E2.card:ℤ))
    (ht:(u-1)*(v-1)  ≤  t) (htop:t  ≤  u*E1.card+v*E2.card-(u-1)*(v-1))
    (w:ℚ) (hw1:∀ z∈E1,(1:ℚ)/z.1-1/z.2=u*w)
    (hw2:∀ z∈E2,(1:ℚ)/z.1-1/z.2=v*w) :
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈A,(1:ℚ)/d)-(∑ z∈E1∪E2,(1:ℚ)/z.2)-t*w := by
  classical
  obtain ⟨i,j,hi,hiA,hj,hjB,heq⟩ :=
    bounded_grid_merge_sharp u v E1.card E2.card t x y hu hv hbez h1 h2 ht htop
  have hi' : i.toNat  ≤  E1.card := by omega
  have hj' : j.toNat  ≤  E2.card := by omega
  obtain ⟨F1,hF1,hc1⟩:=Finset.exists_subset_card_eq hi'
  obtain ⟨F2,hF2,hc2⟩:=Finset.exists_subset_card_eq hj'
  have hd : Disjoint F1 F2 := h12.mono hF1 hF2
  have hf : F1∪F2⊆E1∪E2 := Finset.union_subset_union hF1 hF2
  obtain ⟨S,hSA,hsg,hsp,_,he⟩:=safe_pair_choice_arithmetic A P (E1∪E2) (F1∪F2) M B a
    hB ha hA hg hP hpar hsmooth hpass hE hdis hf
  have hc1' : (F1.card:ℚ) = i := by rw [hc1]; exact_mod_cast Int.toNat_of_nonneg hi
  have hc2' : (F2.card:ℚ) = j := by rw [hc2]; exact_mod_cast Int.toNat_of_nonneg hj
  have hsum : ∑ z∈F1∪F2,((1:ℚ)/z.1-1/z.2)=t*w := by
    rw [Finset.sum_union hd,Finset.sum_congr rfl (fun z hz=>hw1 z (hF1 hz)),
      Finset.sum_congr rfl (fun z hz=>hw2 z (hF2 hz))]
    simp only [Finset.sum_const, nsmul_eq_mul, hc1', hc2']
    have heq' : (u:ℚ)*i+(v:ℚ)*j=t := by exact_mod_cast heq
    calc
      _ = ((u:ℚ)*i+(v:ℚ)*j)*w := by ring
      _ = _ := by rw [heq']
  refine ⟨S,hSA,hsg,hsp,?_⟩
  rw [he ℚ (fun d=>(1:ℚ)/d),hsum]

#print axioms protected_pair_two_grid
end Erdos287
