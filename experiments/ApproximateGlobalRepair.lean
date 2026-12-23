module
public import GlobalReserveRepairMass
public import GreedyMassApproximation
@[expose] public section
namespace Erdos287
open Finset
/-- If an odd backbone and optional sites bracket a target mass, and all
modular rows have disjoint saturated repair reserves, one can approximate
the target and meet every row and gap constraint simultaneously. The
error is bounded by the largest optional weight plus total reserve mass.
This is conditional and does not assert an exact unit sum. -/
theorem approximate_global_repair (A U : ℕ) (B F P I : Finset ℕ)
    (mass : ℕ→ℕ) (R J : ℕ→Finset ℕ)
    (V : ℕ→ℕ→Finset ℕ) (w : ℕ→ℕ→ℕ) (e D : ℕ)
    (hBF : Disjoint B F) (hF : ∀ x∈F,mass x≤e)
    (hlo : (∑ x∈B,mass x)≤D)
    (hhi : D≤(∑ x∈B,mass x)+(∑ x∈F,mass x))
    (hp : ∀ p∈I,0<p)
    (hdis : ∀ p∈I,∀ q∈I,p≠q → Disjoint (R p) (R q))
    (hcover : ∀ p∈I,∀ i∈J p,V p i⊆R p)
    (hinner : ∀ p∈I,∀ i∈J p,∀ j∈J p,i≠j → Disjoint (V p i) (V p j))
    (hsize : ∀ p∈I,(P∩R p).card<(J p).card)
    (hsat : ∀ p∈I,∀ i∈J p,∀ r<p,∃ S⊆V p i,(∑ x∈S,w p x)%p=r)
    (heven : ∀ p∈I,∀ i∈J p,∀ x∈V p i,x%2=0)
    (hodd : ∀ x,A≤x → x≤U → x%2=1 → x∈B) :
    ∃ T : Finset ℕ,
      (∀ p∈I,p∣∑ x∈T∩R p,w p x) ∧
      (∀ n,A≤n → n<U → n∈T∨n+1∈T) ∧
      (∑ x∈T,mass x) ≤ D+(∑ x∈I.biUnion R,mass x) ∧
      D≤(∑ x∈T,mass x)+e+(∑ x∈I.biUnion R,mass x) := by
  classical
  obtain ⟨S,hS,hs,he⟩ := greedy_mass_approximation F mass e hF
    (D-(∑ x∈B,mass x)) (by omega)
  let T := B∪S
  have hd : Disjoint B S := hBF.mono_right hS
  have hT : (∑ x∈T,mass x)=(∑ x∈B,mass x)+(∑ x∈S,mass x) := sum_union hd
  obtain ⟨T',_,hr,hg,_,hu,hl⟩ := global_reserve_repair_mass A U T P I mass R J V w
    hp hdis hcover hinner hsize hsat heven
    (fun x hxa hxu hxo=>mem_union_left _ (hodd x hxa hxu hxo))
  refine ⟨T',hr,hg,?_,?_⟩ <;> omega
#print axioms approximate_global_repair
end Erdos287
