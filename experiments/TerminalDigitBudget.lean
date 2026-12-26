import TerminalLayerBarrier
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- For every cofactor dividing the p-free grid B, its complementary
integer weight B/c is bounded by the positional lower endpoint.
All such weights are distinct. -/
theorem terminal_weight_budget (p j a B:ℕ) (ha:0<a) (hB:0<B)
    (C:Finset ℕ) (hC:∀ c∈C,0<c ∧ c∣B ∧ a≤p^j*c) :
    Set.InjOn (fun c=>B/c) C ∧
      ∀ c∈C,0<B/c ∧ B/c≤(p^j*B)/a := by
  have hpos : ∀ c∈C,0<B/c:=fun c hc=>Nat.div_pos (Nat.le_of_dvd hB (hC c hc).2.1) (hC c hc).1
  constructor
  · intro c hc d hd he
    have h1:=Nat.div_mul_cancel (hC c hc).2.1
    have h2:=Nat.div_mul_cancel (hC d hd).2.1
    change B/c=B/d at he
    rw [←he] at h2
    exact Nat.eq_of_mul_eq_mul_left (hpos c hc) (h1.trans h2.symm)
  · intro c hc
    refine ⟨hpos c hc,(Nat.le_div_iff_mul_le ha).2 ?_⟩
    calc
      _ ≤ (B/c)*(p^j*c) := Nat.mul_le_mul_left _ (hC c hc).2.2
      _ = p^j*((B/c)*c) := by ring
      _ = _ := by rw [Nat.div_mul_cancel (hC c hc).2.1]

theorem terminal_weight_sum (p j a B:ℕ) (ha:0<a) (hB:0<B)
    (C:Finset ℕ) (hC:∀ c∈C,0<c ∧ c∣B ∧ a≤p^j*c) :
    let D:=(p^j*B)/a
    2*(∑ c∈C,B/c)≤D*(D+1) := by
  classical
  dsimp only
  let D:=(p^j*B)/a
  obtain ⟨hinj,hbounds⟩:=terminal_weight_budget p j a B ha hB C hC
  have hsub:C.image (fun c=>B/c)⊆Finset.Icc 1 D := by
    intro d hd
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hd
    exact Finset.mem_Icc.mpr (hbounds c hc)
  have hh:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ=>i) hsub (fun _ _ _=>Nat.zero_le _)
  rw [Finset.sum_image hinj] at hh
  have htri : 2*(∑ i∈Finset.Icc 1 D,i)=D*(D+1) := by
    induction D with
    | zero=>simp
    | succ D ih=>
      have he:Finset.Icc 1 (D+1)=insert (D+1) (Finset.Icc 1 D) := by
        ext i
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      rw [he,Finset.sum_insert (by simp)]
      nlinarith
  calc
    _ ≤ 2*(∑ i∈Finset.Icc 1 D,i) := Nat.mul_le_mul_left _ hh
    _ = _ := htri

/-- The positive integer weight budget must reach p−1 for universal
next-digit coverage. This limitation holds even without blocked sites. -/
theorem terminal_residue_budget_barrier (p j a B:ℕ) [Fact p.Prime]
    (ha:0<a) (hB:0<B) (hunit:B.Coprime p)
    (C:Finset ℕ) (hC:∀ c∈C,0<c ∧ c∣B ∧ a≤p^j*c)
    (hsmall:((p^j*B)/a)*((p^j*B)/a+1)<2*(p-1)) :
    ∃ r:ZMod p,∀ S⊆C,(∑ c∈S,(c:ZMod p)⁻¹)≠r := by
  classical
  have hp:Nat.Prime p:=Fact.out
  let r:=((p-1:ℕ):ZMod p)*(B:ZMod p)⁻¹
  refine ⟨r,?_⟩
  intro S hS hs
  have hweights : ∀ c∈S,(c:ZMod p)⁻¹*(B:ZMod p)=((B/c:ℕ):ZMod p) := by
    intro c hc
    have hcd: c∣B:=(hC c (hS hc)).2.1
    have hcop:c.Coprime p:=Nat.Coprime.coprime_dvd_left hcd hunit
    have he:((B/c:ℕ):ZMod p)*(c:ZMod p)=(B:ZMod p):=by rw [←Nat.cast_mul,Nat.div_mul_cancel hcd]
    have hne:(c:ZMod p)≠0:=by
      intro hz
      have hh:=ZMod.coe_mul_inv_eq_one c hcop
      rw [hz,zero_mul] at hh
      exact zero_ne_one hh
    exact (by rw [mul_comm]; exact ((eq_mul_inv_iff_mul_eq₀ hne).2 he).symm)
  have he:(∑ c∈S,((B/c:ℕ):ZMod p))=((p-1:ℕ):ZMod p) := by
    calc
      _ = ∑ c∈S,(c:ZMod p)⁻¹*(B:ZMod p) := Finset.sum_congr rfl (fun c hc=>(hweights c hc).symm)
      _ = (∑ c∈S,(c:ZMod p)⁻¹)*(B:ZMod p) := by rw [Finset.sum_mul]
      _ = _ := by
        rw [hs]
        dsimp [r]
        rw [mul_assoc,mul_comm (B:ZMod p)⁻¹ (B:ZMod p),ZMod.coe_mul_inv_eq_one B hunit,mul_one]
  rw [←Nat.cast_sum] at he
  have hsum:=terminal_weight_sum p j a B ha hB S (fun c hc=>hC c (hS hc))
  have hlt:∑ c∈S,B/c<p-1:=by omega
  have hp1:p-1<p:=by have h:=hp.two_le; omega
  have hval:=congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (hlt.trans hp1),ZMod.val_natCast_of_lt hp1] at hval
  omega
#print axioms terminal_weight_budget
#print axioms terminal_weight_sum
#print axioms terminal_residue_budget_barrier
end Erdos287
