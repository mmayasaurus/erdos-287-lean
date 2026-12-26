import OffsetBinaryRepair
import ProtectedTwoDigitRepair
open scoped BigOperators
namespace Erdos287

/-- For a pre-cleared finite weight system, lower-layer repairs can
be chosen from disjoint representatives, preserving a bound on
the number of additional removals. -/
theorem protected_finite_offset_binary_repair (E Z:Finset ℕ) (w:ℕ→ℤ)
    (s e:ℕ) (f:ℕ→ℕ) (hN:(2:ℤ)^s∣∑ n∈E,w n)
    (hf:∀ k<e,f k∈E) (hfZ:∀ k<e,f k∉Z)
    (hinj:Set.InjOn f (Finset.range e))
    (hw:∀ k<e,(2:ℤ)^(s+k)∣w (f k) ∧ ¬(2:ℤ)^(s+k+1)∣w (f k)) :
    ∃ R⊆E,R.card≤e ∧ Disjoint R Z ∧ (2:ℤ)^(s+e)∣∑ n∈E\R,w n := by
  classical
  obtain ⟨T,hT,hd⟩:=offset_binary_repair s e (fun k=>w (f k)) (∑ n∈E,w n) hN hw
  let R:=T.image f
  have hR:R⊆E:=by
    intro n hn
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hn
    exact hf k (Finset.mem_range.mp (hT hk))
  have hcard:R.card≤e:=Finset.card_image_le.trans ((Finset.card_le_card hT).trans_eq (Finset.card_range e))
  have hs:(∑ n∈R,w n)=∑ k∈T,w (f k):=Finset.sum_image (fun x hx y hy h=>hinj (hT hx) (hT hy) h)
  have hdec:=Finset.sum_sdiff (f:=w) hR
  rw [hs] at hdec
  have he:∑ n∈E\R,w n=(∑ n∈E,w n)-∑ k∈T,w (f k):=by linarith
  have hRZ:Disjoint R Z:=Finset.disjoint_left.mpr (fun n hn hz=>by
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hn
    exact hfZ k (Finset.mem_range.mp (hT hk)) hz)
  exact ⟨R,hR,hcard,hRZ,he.symm ▸ hd⟩

/-- The first two digits need only a singleton top weight and
an arbitrary second-layer set, possibly empty. All other layers
can then be repaired without touching the top-layer removals. -/
theorem protected_two_digit_then_offset_repair (E H Z:Finset ℕ) (w:ℕ→ℤ) (x e:ℕ)
    (hx:x∈E) (hxZ:x∉Z) (hZ:H.card%2=0 ∨ Disjoint H Z) (hH:H⊆E.erase x)
    (hw:∀ n∈H,w n%4=2)
    (hz:∀ n∈(E.erase x)\H,4∣w n)
    (f:ℕ→ℕ) (hf:∀ k<e,f k∈(E.erase x)\H) (hfZ:∀ k<e,f k∉Z)
    (hinj:Set.InjOn f (Finset.range e))
    (hfw:∀ k<e,(2:ℤ)^(2+k)∣w (f k) ∧ ¬(2:ℤ)^(2+k+1)∣w (f k)) :
    ∃ R⊆E,R.card≤e+2 ∧ Disjoint R Z ∧ x∈R ∧ (2:ℤ)^(e+2)∣∑ n∈E\R,w n := by
  classical
  obtain ⟨P,hP,hcardP,hPZ,hxP,hPform,hp⟩:=protected_two_low_digits_repair E w x hx H Z hxZ hZ hH hw hz
  have hp':(2:ℤ)^2∣∑ n∈E\P,w n:=by norm_num;exact hp
  obtain ⟨Q,hQ,hcardQ,hQZ,hq⟩:=protected_finite_offset_binary_repair (E\P) Z w 2 e f hp'
    (fun k hk=>by
      have hh:=Finset.mem_sdiff.mp (hf k hk)
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hh.1).2,?_⟩
      intro h
      exact (hPform _ h).elim (Finset.mem_erase.mp hh.1).1 hh.2)
    hfZ hinj hfw
  refine ⟨P∪Q,Finset.union_subset hP (hQ.trans Finset.sdiff_subset),
    (Finset.card_union_le _ _).trans (by omega),Finset.disjoint_union_left.mpr ⟨hPZ,hQZ⟩,Finset.mem_union_left _ hxP,?_⟩
  have he:E\(P∪Q)=(E\P)\Q:=by ext n;simp;tauto
  rw [he,show e+2=2+e by omega]
  exact hq
#print axioms protected_finite_offset_binary_repair
#print axioms protected_two_digit_then_offset_repair
end Erdos287
