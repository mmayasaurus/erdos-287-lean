import CompactDemandResidueRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def demandCentre {α:Type*} [DecidableEq α] (R D:Finset α) (w:α→ℕ):ℕ :=
  (∑ x∈D,w x)+(∑ x∈R,w x)

def demandReflect (m c r:ℕ):ℕ := (c%m+m-r)%m

theorem demand_reflect_mod (m c r:ℕ) (hm:0<m) (hr:r<m):
    (r+demandReflect m c r)%m=c%m := by
  unfold demandReflect
  rw [Nat.add_mod_mod]
  have he:r+(c%m+m-r)=c%m+m:=by omega
  rw [he,Nat.add_mod_right,Nat.mod_mod]

theorem demand_reflect_involution (m c r:ℕ) (hm:0<m) (hr:r<m):
    demandReflect m c (demandReflect m c r)=r := by
  have hlt: demandReflect m c r<m:=Nat.mod_lt _ hm
  have h1:=demand_reflect_mod m c r hm hr
  have h2:=demand_reflect_mod m c (demandReflect m c r) hm hlt
  have hh: demandReflect m c r+r ≡ demandReflect m c r+demandReflect m c (demandReflect m c r) [MOD m]:=by
    change (demandReflect m c r+r)%m=_
    rw [Nat.add_comm _ r,h1,h2]
  have hq:=Nat.ModEq.add_left_cancel' (demandReflect m c r) hh
  exact (hq.eq_of_lt_of_lt hr (Nat.mod_lt _ hm)).symm

theorem shifted_reflect_mem {α:Type*} [DecidableEq α] (R D:Finset α)
    (w:α→ℕ) (m:ℕ) (hm:0<m) (hD:D⊆R) (r:ℕ)
    (hr:r∈shiftedDemandResidues R D w m):
    demandReflect m (demandCentre R D w) r∈shiftedDemandResidues R D w m := by
  classical
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hr
  have ht:T⊆R\D:=Finset.mem_powerset.mp hT
  let C:Finset α:=(R\D)\T
  have hC:C⊆R\D:=Finset.sdiff_subset
  have hs:(∑ x∈D,w x)+(∑ x∈R\D,w x)=∑ x∈R,w x:=by
    rw [←Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx))]
    congr 1
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|h);exact hD h;exact h.1
    · intro hx;by_cases hd:x∈D
      · exact Or.inl hd
      · exact Or.inr ⟨hx,hd⟩
  have hs2:(∑ x∈T,w x)+(∑ x∈C,w x)=∑ x∈R\D,w x:=by
    rw [←Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx))]
    congr 1
    ext x
    simp only [C,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|h);exact Finset.mem_sdiff.mp (ht h);exact h.1
    · intro hx;by_cases hd:x∈T
      · exact Or.inl hd
      · exact Or.inr ⟨hx,hd⟩
  let N:ℕ:=(∑ x∈D,w x)+(∑ x∈T,w x)
  let Q:ℕ:=(∑ x∈D,w x)+(∑ x∈C,w x)
  have he:N+Q=demandCentre R D w:=by
    dsimp [N,Q,demandCentre]
    omega
  have hq:(N%m+Q%m)%m=demandCentre R D w%m:=by rw [←Nat.add_mod,he]
  have hq2:=demand_reflect_mod m (demandCentre R D w) (N%m) hm (Nat.mod_lt _ hm)
  have hh:N%m+Q%m ≡ N%m+demandReflect m (demandCentre R D w) (N%m) [MOD m]:=hq.trans hq2.symm
  have hcon:=Nat.ModEq.add_left_cancel' (N%m) hh
  have hEq:Q%m=demandReflect m (demandCentre R D w) (N%m):=
    hcon.eq_of_lt_of_lt (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
  exact Finset.mem_image.mpr ⟨C,Finset.mem_powerset.mpr hC,hEq⟩

theorem reflected_demand_rank_bound {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ) (hm:0<m)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x):
    ((D.image (fun d=>w d%m))∪
      (D.image (fun d=>demandReflect m (demandCentre R D w) (w d%m)))).card
       ≤ (shiftedDemandResidues R D w m).card := by
  apply Finset.card_le_card
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp h
    exact demand_single_residue_mem R D w m hD hbad hmin d hd
  · obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp h
    exact shifted_reflect_mem R D w m hm hD _
      (demand_single_residue_mem R D w m hD hbad hmin d hd)

theorem demand_reflected_zero_absent {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ) (hm:0<m) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x):
    demandCentre R D w%m∉shiftedDemandResidues R D w m := by
  intro h
  have hh:=shifted_reflect_mem R D w m hm hD _ h
  have hz:demandReflect m (demandCentre R D w) (demandCentre R D w%m)=0:=by
    unfold demandReflect
    rw [Nat.add_sub_cancel_left,Nat.mod_self]
  rw [hz] at hh
  exact demand_zero_absent R D w m hD hbad hh
#print axioms shifted_reflect_mem
#print axioms reflected_demand_rank_bound
#print axioms demand_reflected_zero_absent
end Erdos287
