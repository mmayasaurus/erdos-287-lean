import CompactReserveFamily
import Mathlib.Data.Nat.Log
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0

def ordinalStep (j:ℕ):ℕ := 2^(Nat.log 2 j / 4)
def ordinalReserve (j:ℕ):Prop := ordinalStep j ∣ j
instance (j:ℕ) : Decidable (ordinalReserve j) := inferInstanceAs (Decidable (ordinalStep j ∣ j))

theorem step_dvd (i j:ℕ) (h:i≤j):ordinalStep i∣ordinalStep j := by
  unfold ordinalStep
  exact pow_dvd_pow _ (Nat.div_le_div_right (Nat.log_mono_right h))

theorem step_fourth_le (j:ℕ) (hj:0<j):ordinalStep j^4≤j:=by
  unfold ordinalStep
  rw [←pow_mul]
  have h: Nat.log 2 j / 4 * 4≤Nat.log 2 j:=Nat.div_mul_le_self _ _
  exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 hj.ne')

theorem step_unbounded (k:ℕ):ordinalStep (2^(4*k))=2^k:=by
  unfold ordinalStep
  rw [Nat.log_pow (by decide:1<2)]
  congr 1
  omega

theorem ordinal_reserve_interval (a b:ℕ) (hab:a≤b):
    b/ordinalStep b-a/ordinalStep b ≤
      ((Finset.Ioc a b).filter (fun j=>ordinalReserve j)).card := by
  classical
  let q:=ordinalStep b
  have hq:0<q:=by dsimp [q,ordinalStep];positivity
  let T:Finset ℕ:=(Finset.Ioc (a/q) (b/q)).image (fun t=>q*t)
  have hsub:T⊆(Finset.Ioc a b).filter (fun j=>ordinalReserve j):=by
    intro j hj
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨htl,hth⟩:=Finset.mem_Ioc.mp ht
    have h1:a<q*t:=by
      have hh: a/q<t:=htl
      exact (Nat.div_lt_iff_lt_mul hq).mp hh |>.trans_le (by rw [mul_comm])
    have h2:q*t≤b:=by
      have hh:= (Nat.le_div_iff_mul_le hq).mp hth
      simpa [mul_comm] using hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1,h2⟩,?_⟩
    exact (step_dvd _ _ h2).trans (dvd_mul_right q t)
  have hc:T.card=b/q-a/q:=by
    unfold T
    rw [Finset.card_image_of_injOn]
    · exact Nat.card_Ioc _ _
    · intro x hx y hy h
      exact Nat.eq_of_mul_eq_mul_left hq h
  exact hc.ge.trans (Finset.card_le_card hsub)

theorem ordinal_reserve_upper (a b:ℕ):
    ((Finset.range (b+1)).filter (fun j=>ordinalReserve j)).card≤
      a+(b/ordinalStep a+1) := by
  classical
  let q:=ordinalStep a
  have hq:0<q:=by dsimp [q,ordinalStep];positivity
  let T:Finset ℕ:=(Finset.range a)∪((Finset.range (b/q+1)).image (fun t=>q*t))
  have hsub:((Finset.range (b+1)).filter (fun j=>ordinalReserve j))⊆T:=by
    intro j hj
    obtain ⟨hj1,hj2⟩:=Finset.mem_filter.mp hj
    have hjb:j≤b:=by simpa using hj1
    by_cases h:j<a
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
    · have hdiv:q∣j:=(step_dvd a j (by omega)).trans hj2
      obtain ⟨t,ht⟩:=hdiv
      have htb:t≤b/q:=(Nat.le_div_iff_mul_le hq).2 (by rw [←mul_comm,←ht];exact hjb)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (by omega),ht.symm⟩)
  calc
    _≤T.card:=Finset.card_le_card hsub
    _≤(Finset.range a).card+((Finset.range (b/q+1)).image (fun t=>q*t)).card:=Finset.card_union_le _ _
    _≤a+(b/q+1):=by simpa using Nat.add_le_add_left (Finset.card_image_le (s:=Finset.range (b/q+1)) (f:=fun t=>q*t)) a

#print axioms ordinal_reserve_interval
#print axioms ordinal_reserve_upper
end Erdos287.FreeLayerLift.TopMenuFamily
