module

public import P287.Main
public import FinAdapter
public import BridgeCore

@[expose] public section


namespace Erdos287

theorem sum_fin_get (xs : List Nat) :
    (∑ i : Fin xs.length, (1 : ℚ) / (xs.get i : ℚ)) = unitSum xs := by
  induction xs with
  | nil => simp [unitSum]
  | cons a ys ih =>
    rw [show (∑ i : Fin (a::ys).length, (1 : ℚ) / ((a::ys).get i : ℚ)) =
      (1 : ℚ) / (a : ℚ) + ∑ i : Fin ys.length, (1 : ℚ) / (ys.get i : ℚ) by
        exact Fin.sum_univ_succ (fun i : Fin (ys.length+1) => (1 : ℚ) / ((a::ys).get i : ℚ))]
    rw [ih]
    rfl

theorem initial_gap_adapted (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hlen : 2 ≤ xs.length)
    (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1)
    (hb : M ≤ 382613443) :
    ¬ smallGaps xs := by
  intro hg
  have hmono : StrictMono xs.get := fun _ _ hij => strictMono_get_of_smallGaps xs hg hij
  have hfirst := hpos (xs.get ⟨0, by omega⟩) (List.get_mem _ _)
  have hsum : (∑ i : Fin xs.length, ((xs.get i : ℚ))⁻¹) = 1 := by
    exact (by simpa only [one_div] using (sum_fin_get xs).trans he)
  have hlast : xs.get ⟨xs.length-1, by omega⟩ = M :=
    last_is_max_of_smallGaps xs M hg (by omega) hm
  have hgap := Main.erdos287_below hlen xs.get hmono hfirst hsum (by rw [hlast]; exact hb)
  have hup : PCI.max_gap xs.length xs.get ≤ 2 := by
    unfold PCI.max_gap
    apply Finset.sup_le
    intro i _
    have hh := smallGaps_next xs hg i.val (by have := i.isLt; omega)
    change xs[i.val+1] - xs[i.val] ≤ 2
    omega
  omega


theorem initial_interval :
    intervalExcluded 2
      382613443 := by
  intro xs M hx hmem hmax _ hb
  rcases hx with ⟨hlen, hpos, hg, he⟩
  have hm := List.max?_eq_some_iff.mpr ⟨hmem, hmax⟩
  have hsum := (unitSum_one_iff xs (fun d hd => by have := hpos d hd; omega)).mpr he
  exact initial_gap_adapted xs M hm hlen hpos hsum hb hg

#print axioms initial_interval
end Erdos287
