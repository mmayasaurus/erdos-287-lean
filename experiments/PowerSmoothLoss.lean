import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Count positive integers at most X divisible by a given d. -/
theorem card_positive_multiples_bound (X d:ℕ) (hd:0<d) :
    ((Finset.Icc 1 X).filter (fun s=>d∣s)).card≤X/d := by
  classical
  let S := (Finset.Icc 1 X).filter (fun s=>d∣s)
  have hinj : Set.InjOn (fun s:ℕ=>s/d) (↑S:Set ℕ):=by
    intro a ha b hb he
    change a/d=b/d at he
    have hda:= (Finset.mem_filter.mp ha).2
    have hdb:= (Finset.mem_filter.mp hb).2
    calc
      a = a/d*d := (Nat.div_mul_cancel hda).symm
      _ = b/d*d := by rw [he]
      _ = b := Nat.div_mul_cancel hdb
  have hsub:S.image (fun s=>s/d)⊆Finset.Icc 1 (X/d):=by
    intro z hz
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hsI,hds⟩:=Finset.mem_filter.mp hs
    obtain ⟨hs1,hsX⟩:=Finset.mem_Icc.mp hsI
    have hh:d≤s:=Nat.le_of_dvd (by omega) hds
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.div_pos hh hd).ne',Nat.div_le_div_right hsX⟩
  change S.card≤_
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem telescoping_inverse_square_tail (H N:ℕ) (hH:0<H) (hHN:H≤N) :
    ∑ r∈Finset.Ico (H+1) (N+1), (1:ℚ)/(r:ℚ)^2 ≤ 1/(H:ℚ)-1/(N:ℚ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h:N<H
    · have he:H=N+1:=by omega
      subst H
      simp
    · have hN:H≤N:=by omega
      rw [Finset.sum_Ico_succ_top (by omega : H+1≤N+1)]
      have hh:=ih hN
      have hNp:(0:ℚ)<N:=by exact_mod_cast (show 0<N by omega)
      have hN1:(0:ℚ)<(N:ℚ)+1:=by positivity
      have hstep:(1:ℚ)/((N:ℚ)+1)^2 ≤ 1/(N:ℚ)-1/((N:ℚ)+1):=by
        field_simp
        nlinarith
      push_cast
      linarith

#print axioms card_positive_multiples_bound
#print axioms telescoping_inverse_square_tail
end Erdos287

namespace Erdos287
/-- Multiples of squares of large bases occupy at most X/H slots.
This bounds large-prime-square contamination before restricting
to smooth or prime-power-buffered multipliers. -/
theorem large_square_divisor_loss (X H N:ℕ) (hH:0<H) (hHN:H≤N)
    (S:Finset ℕ) (hS:∀ s∈S,1≤s∧s≤X∧∃ r∈Finset.Ico (H+1) (N+1),r^2∣s) :
    (S.card:ℚ)≤(X:ℚ)/H := by
  classical
  let I:=Finset.Ico (H+1) (N+1)
  let F:ℕ→Finset ℕ:=fun r=>(Finset.Icc 1 X).filter (fun s=>r^2∣s)
  have hsub:S⊆I.biUnion F:=by
    intro s hs
    obtain ⟨hs1,hsX,r,hr,hd⟩:=hS s hs
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1,hsX⟩,hd⟩⟩
  have hcard:S.card≤∑ r∈I,(F r).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardR:(S.card:ℚ)≤∑ r∈I,((F r).card:ℚ):=by exact_mod_cast hcard
  have hsumb:∑ r∈I,((F r).card:ℚ)≤∑ r∈I,(X:ℚ)/(r:ℚ)^2 := by
    apply Finset.sum_le_sum
    intro r hr
    have hr1:0<r:=by have := (Finset.mem_Ico.mp hr).1; omega
    have hh:=card_positive_multiples_bound X (r^2) (pow_pos hr1 _)
    have hdiv:((F r).card:ℚ)*(r:ℚ)^2≤X:=by
      exact_mod_cast (Nat.mul_le_mul_right (r^2) hh).trans (Nat.div_mul_le_self X (r^2))
    exact (le_div_iff₀ (by positivity)).mpr hdiv
  calc
    _ ≤ ∑ r∈I,(X:ℚ)/(r:ℚ)^2 := hcardR.trans hsumb
    _ = (X:ℚ)*∑ r∈I,(1:ℚ)/(r:ℚ)^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr; ring
    _ ≤ (X:ℚ)*(1/(H:ℚ)-1/(N:ℚ)) := mul_le_mul_of_nonneg_left (telescoping_inverse_square_tail H N hH hHN) (by positivity)
    _ ≤ (X:ℚ)/H := by rw [show (X:ℚ)/H=(X:ℚ)*(1/H) by ring]; exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

#print axioms large_square_divisor_loss
end Erdos287

namespace Erdos287
/-- For any fixed exponent e≥2, contamination by large prime powers
can be bounded using the same convergent square-divisor tail. -/
theorem high_base_power_loss (X H N:ℕ) (hH:0<H) (hHN:H≤N)
    (S:Finset ℕ) (hS:∀ s∈S,1≤s∧s≤X∧∃ r∈Finset.Ico (H+1) (N+1),∃ e≥2,r^e∣s) :
    (S.card:ℚ)≤(X:ℚ)/H := by
  apply large_square_divisor_loss X H N hH hHN S
  intro s hs
  obtain ⟨hs1,hsX,r,hr,e,he,hd⟩:=hS s hs
  exact ⟨hs1,hsX,r,hr,dvd_trans (pow_dvd_pow r he) hd⟩

/-- A positive-density supply of smooth p-free parity multipliers
survives removal of all large-base higher-power contamination. -/
theorem smooth_eligible_after_square_pruning (X H N:ℕ) (hH:0<H) (hHN:H≤N)
    (E B:Finset ℕ) (ρ:ℚ)
    (hE:ρ*X≤E.card)
    (hB:∀ s∈B,1≤s∧s≤X∧∃ r∈Finset.Ico (H+1) (N+1),∃ e≥2,r^e∣s)
    (hmargin:2/(H:ℚ)≤ρ) :
    ρ*X/2≤((E \ B).card:ℚ) := by
  have hBnd:=high_base_power_loss X H N hH hHN B hB
  have hc:=Finset.card_le_card_sdiff_add_card (s:=E) (t:=B)
  have hcR:(E.card:ℚ)≤((E \ B).card:ℚ)+B.card:=by exact_mod_cast hc
  have hh:=mul_le_mul_of_nonneg_right hmargin (show 0≤(X:ℚ) by positivity)
  rw [show (2:ℚ)/H*X=2*((X:ℚ)/H) by ring] at hh
  linarith

#print axioms high_base_power_loss
#print axioms smooth_eligible_after_square_pruning
end Erdos287

namespace Erdos287
/-- Small-base high powers can be removed by a single threshold power
per base: if every bad small base has a fixed divisor greater than Y,
at most X times the number of bases divided by Y sites are lost. -/
theorem small_base_threshold_power_loss (X Y H:ℕ) (hY:0<Y)
    (F:ℕ→ℕ) (hF:∀ r∈Finset.Icc 2 H,Y≤F r)
    (S:Finset ℕ) (hS:∀ s∈S,1≤s∧s≤X∧∃ r∈Finset.Icc 2 H,F r∣s) :
    (S.card:ℚ)≤(X:ℚ)*H/Y := by
  classical
  let I:=Finset.Icc 2 H
  let T:ℕ→Finset ℕ:=fun r=>(Finset.Icc 1 X).filter (fun s=>F r∣s)
  have hsub:S⊆I.biUnion T:=by
    intro s hs
    obtain ⟨hs1,hsX,r,hr,hdiv⟩:=hS s hs
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1,hsX⟩,hdiv⟩⟩
  have hcard:S.card≤∑ r∈I,(T r).card:=(Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hlocal:∀ r∈I,(T r).card≤X/Y:=by
    intro r hr
    have hFr:0<F r:=hY.trans_le (hF r hr)
    exact (card_positive_multiples_bound X (F r) hFr).trans (Nat.div_le_div_left (hF r hr) hY)
  have hh:=Finset.sum_le_sum hlocal
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  have hI:I.card≤H:=by simp [I,Nat.card_Icc]
  have hcnt:S.card≤H*(X/Y) := hcard.trans (hh.trans (Nat.mul_le_mul_right _ hI))
  have hmul:S.card*Y≤H*X:=by
    calc
      _ ≤ (H*(X/Y))*Y:=Nat.mul_le_mul_right _ hcnt
      _ = H*((X/Y)*Y):=by ring
      _ ≤ H*X:=Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  apply (le_div_iff₀ (by exact_mod_cast hY)).mpr
  exact_mod_cast (show S.card*Y≤X*H by simpa [mul_comm] using hmul)

#print axioms small_base_threshold_power_loss
end Erdos287
