import CompactDemandSmallToggle
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_small_toggle_obstruction (p K e:ℕ) [Fact p.Prime]
    (R D:Finset ℕ) (w:ℕ→ℕ)
    (he:0 < e) (heb:e≤K) (hp:2*K^2 < p)
    (hK:∀ d∈D,e≤d ∧ d≤K) (hD:D⊆R) (hne:D.Nonempty)
    (heR:e∈R\D)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hwe:(w e:ZMod p)=(e:ZMod p)⁻¹)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x):
    D.card+2≤p := by
  classical
  obtain ⟨T,hT,hEq⟩:=exists_demand_cube_witnesses R D w p hD hbad hmin
  have hE:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p):=by
    intro d hd
    have h:=congrArg (fun n:ℕ=>(n:ZMod p)) (hEq d hd)
    simpa only [ZMod.natCast_mod] using h
  have ha:=inverse_small_toggle_rank p K e D w T he heb hp hK hw hwe hE
  have hC:=demand_cube_cauchy_strict p R D {e} w T hD hne hT
    (Finset.singleton_subset_iff.mpr heR) hbad
  have hn:(w e:ZMod p)≠0:=by
    rw [hwe]; apply inv_ne_zero
    intro hh
    have :=Nat.le_of_dvd he ((ZMod.natCast_eq_zero_iff e p).mp hh)
    nlinarith [Nat.le_mul_self K]
  have hsub:({0,(w e:ZMod p)}:Finset (ZMod p))⊆subsetWeights p {e} w:=by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩
    · exact Finset.mem_image.mpr ⟨{e},Finset.mem_powerset.mpr (Finset.Subset.rfl),by simp⟩
  have hz:=Finset.card_le_card hsub
  have hz2:({0,(w e:ZMod p)}:Finset (ZMod p)).card=2:=by simp [Finset.card_insert_of_notMem,Ne.symm hn]
  rw [hz2] at hz
  have hu:=Finset.card_le_card (Finset.subset_union_left (s₁:=witnessAnchors p D {e} w T)
    (s₂:=(witnessAnchors p D {e} w T).image (fun a=>(demandCentre R D w:ZMod p)-
      ((∑ x∈({e}:Finset ℕ),w x:ℕ):ZMod p)-a)))
  omega

#print axioms inverse_small_toggle_obstruction
end Erdos287
