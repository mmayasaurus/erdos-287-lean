import CompactAllPrimeTrimSupply2
import CompactTrimmedDescending
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Abstract simultaneous family of protected cofactor menus. -/
structure TrimFamily (B:ℕ) (I:Finset ℕ) (R:ℕ→ℕ) where
  menu : ℕ→ℕ→Finset ℕ
  props : ∀ p∈I,∀ j:ℕ,0<j→j≤Nat.log p B-R p→
    (menu p j).card≤max 1 (deepBase p).card ∧
    (∀ k∈menu p j,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
      (∀ q∈I,p≤q→¬q∣k)∧
      p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
      p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
    (∀ x:ZMod p,∃ T⊆menu p j,(∑ k∈T,(k:ZMod p)⁻¹)=x)

theorem trim_family_exists (H:ℕ) (I:Finset ℕ) (hH:3≤H)
    (hI:∀ p∈I,p.Prime∧p≤H):
    ∃ R:ℕ→ℕ,∃ Bmin:ℕ,∀ B≥Bmin,5∣B→Nonempty (TrimFamily B I R) := by
  obtain ⟨R,Bmin,h⟩:=all_prime_trim_depth_selection H I hH hI
  refine ⟨R,Bmin,?_⟩
  intro B hB h5
  classical
  let menu:ℕ→ℕ→Finset ℕ:=fun p j=>if h':p∈I∧0<j∧j≤Nat.log p B-R p then Classical.choose (h B hB h5 p h'.1 j h'.2.1 h'.2.2) else ∅
  refine ⟨⟨menu,?_⟩⟩
  intro p hp j hj hj'
  simp only [menu,dif_pos (show p∈I∧0<j∧j≤Nat.log p B-R p from ⟨hp,hj,hj'⟩)]
  exact Classical.choose_spec (h B hB h5 p hp j hj hj')

namespace TrimFamily
variable {B:ℕ} {I:Finset ℕ} {R:ℕ→ℕ}

def layer (F:TrimFamily B I R) (p i:ℕ):Finset ℕ:=
  (F.menu p (Nat.log p B-R p-i)).image (fun k=>p^(Nat.log p B-R p-i)*k)
def row (F:TrimFamily B I R) (p:ℕ):Finset ℕ:=(Finset.range (Nat.log p B-R p)).biUnion (F.layer p)

theorem layer_geometry (F:TrimFamily B I R) (p i:ℕ) (hp:p∈I) (hi:i<Nat.log p B-R p) (d:ℕ) (hd:d∈F.layer p i)
    (hP:∀ q∈I,q.Prime):
    (B+4)/5<d∧d<B∧Even d∧p∣d∧
      (∀ q∈I,p<q→¬q∣d)∧
      d∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
      d∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q)) := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  let j:=Nat.log p B-R p-i
  have hj:0<j:=by dsimp [j];omega
  have hu:= (F.props p hp j hj (by dsimp [j];omega)).2.1 k hk
  refine ⟨hu.1,hu.2.1,hu.2.2.1,dvd_mul_of_dvd_left (dvd_pow_self p hj.ne') _,?_,hu.2.2.2.2.1,hu.2.2.2.2.2⟩
  intro q hq hpq hd
  rcases (hP q hq).dvd_mul.mp hd with h|h
  · exact (ne_of_gt hpq) ((Nat.prime_dvd_prime_iff_eq (hP q hq) (hP p hp)).mp ((hP q hq).dvd_of_dvd_pow h))
  · exact hu.2.2.2.1 q hq hpq.le h

theorem row_geometry (F:TrimFamily B I R) (p:ℕ) (hp:p∈I) (d:ℕ) (hd:d∈F.row p)
    (hP:∀ q∈I,q.Prime):
    (B+4)/5<d∧d<B∧Even d∧p∣d∧
      (∀ q∈I,p<q→¬q∣d)∧
      d∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
      d∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q)) := by
  obtain ⟨i,hi,hd⟩:=Finset.mem_biUnion.mp hd
  exact F.layer_geometry p i hp (Finset.mem_range.mp hi) d hd hP

theorem row_card (F:TrimFamily B I R) (p:ℕ) (hp:p∈I):
    (F.row p).card≤max 1 (deepBase p).card*(Nat.log p B-R p) := by
  unfold row
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑ i∈Finset.range (Nat.log p B-R p),max 1 (deepBase p).card:=Finset.sum_le_sum (fun i hi=>Finset.card_image_le.trans ((F.props p hp _ (by have :=Finset.mem_range.mp hi;omega) (by omega)).1))
    _=max 1 (deepBase p).card*(Nat.log p B-R p):=by simp [Nat.mul_comm]
#print axioms trim_family_exists
#print axioms row_geometry
#print axioms row_card
end TrimFamily
end Erdos287.FreeLayerLift
