import CompactDemandHyperedge
import CompactSupportedGrid
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rankTenL : ℕ := 1338732698099617771007100456288483529606777315334000312522347954570260559149730981244300767341923984071045928270909664000

theorem rank_ten_row_actual :
  (Finset.Icc 40 280).filter (fun d=>17∣d)=rankTenRow := by decide +kernel

theorem rank_ten_actual_weight :
    ∀ d∈Finset.Icc 40 280,0<d ∧ d∣17*rankTenL ∧
      (17*rankTenL)/d ≡ rankTenL*(if 17∣d then rankTenWeight d else 0) [MOD 17] := by
  decide +kernel
theorem rank_ten_actual_omission (S:Finset ℕ) (hS:S⊆Finset.Icc 40 280)
    (h: (∑ d∈S,(1:ℚ)/d)=1) :
    ¬rankTenDemand⊆S := by
  classical
  let R:=S.filter (fun d=>17∣d)
  let L:=rankTenL
  have hrow:R⊆rankTenRow:=by
    intro d hd
    obtain ⟨hdS,hd17⟩:=Finset.mem_filter.mp hd
    rw [←rank_ten_row_actual]
    exact Finset.mem_filter.mpr ⟨hS hdS,hd17⟩
  have hp:∀ d∈S,0<d:=fun d hd=>(rank_ten_actual_weight d (hS hd)).1
  have hdiv:∀ d∈S,d∣17*L:=fun d hd=>(rank_ten_actual_weight d (hS hd)).2.1
  have hweights:∀ d∈S,(17*L)/d ≡ L*(if 17∣d then rankTenWeight d else 0) [MOD 17]:=
    fun d hd=>(rank_ten_actual_weight d (hS hd)).2.2
  have hLcop:Nat.Coprime 17 L:=by decide +kernel
  have hpos:0<17*L:=by decide +kernel
  have hs:(∑ d∈S,(17*L)/d)=17*L:=by
    have he:(∑ d∈S,(1:ℚ)/d) = ((∑ d∈S,(17*L)/d:ℕ):ℚ)/(17*L:ℕ):=by
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hh:(((17*L)/d:ℕ):ℚ)*(d:ℚ)=(17*L:ℕ):=by exact_mod_cast Nat.div_mul_cancel (hdiv d hd)
      rw [←show ((17*L:ℕ):ℚ)=(17:ℚ)*(L:ℚ) by push_cast; rfl]
      apply (div_eq_div_iff (show (d:ℚ)≠0 by exact_mod_cast (hp d hd).ne') (show ((17*L:ℕ):ℚ)≠0 by exact_mod_cast hpos.ne')).mpr
      simpa [mul_comm] using hh.symm
    rw [h] at he
    have hq:((∑ d∈S,(17*L)/d:ℕ):ℚ)=(17*L:ℕ):=by
      have hh:= (eq_div_iff (show ((17*L:ℕ):ℚ)≠0 by exact_mod_cast hpos.ne')).mp he
      linarith
    exact_mod_cast hq
  have hc:17∣∑ d∈S,(17*L)/d:=by rw [hs]; exact dvd_mul_right 17 L
  have hz:17∣∑ d∈S,if 17∣d then rankTenWeight d else 0 :=
    (supported_grid_dvd_iff S 17 L _ hLcop hweights).mp hc
  rw [←Finset.sum_filter] at hz
  intro hD
  apply rank_ten_impossible
  refine ⟨R,hrow,?_,hz⟩
  intro d hd
  have hsub:rankTenDemand⊆rankTenRow:=by decide
  exact Finset.mem_filter.mpr ⟨hD hd,Nat.dvd_of_mod_eq_zero (rank_ten_weight_inverse d (hsub hd)).1⟩

#print axioms rank_ten_actual_omission
end Erdos287
