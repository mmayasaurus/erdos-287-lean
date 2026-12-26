import AlternativeClearSelection
import DigitReserveBudget
open scoped BigOperators
namespace Erdos287

/-- Select one representative per disjoint alternative list while
preserving each required residue. It suffices to protect a single
clear site per residue class rather than the entire reserve. -/
theorem clear_digit_representatives {I:Type*} [DecidableEq I] (p:ℕ)
    (W A B:Finset ℕ) (R:Finset I) (S:I→Finset ℕ) (a b:ℕ)
    (wgt:ℕ→ℕ) (ρ:I→ZMod p)
    (hS:∀ i∈R,∀ n∈S i,0<n)
    (hne:∀ i∈R,(S i).Nonempty)
    (hinside:∀ w∈W,∀ i∈R,∀ n∈S i,a<w*n ∧ w*n<b)
    (hW:3*((Finset.Icc a b\A)∪(Finset.Icc a b\B)).card*R.card<W.card)
    (hρ:∀ w∈W,∀ i∈R,∀ n∈S i,(wgt (w*n):ZMod p)=ρ i)
    (hinj:Set.InjOn ρ R) :
    ∃ w∈W,∃ C:Finset ℕ,C.card=R.card ∧
      (∀ n∈C,ClearSite A a b n ∧ ClearSite B a b n) ∧
      C.image (fun n=>(wgt n:ZMod p))=R.image ρ := by
  classical
  obtain ⟨w,hw,h⟩:=common_clear_alternatives W A B R S a b hS hne hinside hW
  have hex:∀ i∈R,∃ d:ℕ,ClearSite A a b d ∧ ClearSite B a b d ∧ (wgt d:ZMod p)=ρ i := by
    intro i hi
    obtain ⟨n,hn,h1,h2⟩:=h i hi
    exact ⟨w*n,h1,h2,hρ w hw i hi n hn⟩
  let f : I→ℕ:=fun i=>if hi:i∈R then Classical.choose (hex i hi) else 0
  have hf:∀ i∈R,ClearSite A a b (f i) ∧ ClearSite B a b (f i) ∧ (wgt (f i):ZMod p)=ρ i := by
    intro i hi
    dsimp only [f]
    rw [dif_pos hi]
    exact Classical.choose_spec (hex i hi)
  have hfInj:Set.InjOn f R := by
    intro i hi j hj he
    apply hinj hi hj
    rw [←(hf i hi).2.2,←(hf j hj).2.2,he]
  refine ⟨w,hw,R.image f,Finset.card_image_of_injOn hfInj,?_,?_⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    exact ⟨(hf i hi).1,(hf i hi).2.1⟩
  · ext r
    constructor
    · intro hr
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hr
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨i,hi,(hf i hi).2.2.symm⟩
    · intro hr
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr
      exact Finset.mem_image.mpr ⟨f i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,(hf i hi).2.2⟩
#print axioms clear_digit_representatives
end Erdos287
