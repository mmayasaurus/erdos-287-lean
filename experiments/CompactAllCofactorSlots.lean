import CompactAllCofactorSpacing
import CompactOneCofactorSlots
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem multi_rows_contact_card_all_cofactor (p q m E F R S X Y K:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hY:2*K*Y<X*X) (hK:p^R≤K)
    (a b:ℕ→ℕ) (hjump:∀ i<m,∀ j<m,i<j→K<p^(a j-a i)∧a i<a j)
    (hL:∀ i<m,X≤p^(E+a i)) (hU:∀ i<m,p^(E+a i)≤Y)
    (hQL:∀ i<m,X≤q^(F+b i)):
    ∃ C:Finset ℕ,C.card≤1 ∧ ∀ i<m,
      (∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈C := by
  classical
  let P:=fun i:ℕ=>∃ k l:ℕ,0<k∧k≤K∧∃ c:ℤ,(c=1∨c= -1)∧(k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=c
  let C:=(Finset.range m).filter P
  have hm (i:ℕ):i∈C ↔ i<m∧P i:=by simp [C]
  have hcard:C.card≤1:=by
    rw [Finset.card_le_one]
    intro i hi j hj
    obtain ⟨hi,k,l,hk,hkK,c,hc,he⟩:=(hm i).mp hi
    obtain ⟨hj,k',l',hk',hkK',c',hc',he'⟩:=(hm j).mp hj
    rcases lt_trichotomy i j with h|h|h
    · obtain ⟨hjump,ha⟩:=hjump i hi j hj h
      exact False.elim (all_cofactor_spacing p q k k' l l' (E+a i) (F+b i) (E+a j) (F+b j) X Y K hp hq hk hk' hkK hkK' hY (hL i hi) (hU j hj) (hQL i hi) (hQL j hj) (by omega) (by simpa only [Nat.add_sub_add_left] using hjump) c c' hc hc' he he')
    · exact h
    · obtain ⟨hjump,ha⟩:=hjump j hj i hi h
      exact False.elim (all_cofactor_spacing p q k' k l' l (E+a j) (F+b j) (E+a i) (F+b i) X Y K hp hq hk' hk hkK' hkK hY (hL j hj) (hU i hi) (hQL j hj) (hQL i hi) (by omega) (by simpa only [Nat.add_sub_add_left] using hjump) c' c hc' hc he' he)
  refine ⟨C,hcard,?_⟩
  intro i hi h
  obtain ⟨k,hk,l,hl,h⟩:=h
  have hk':=Finset.mem_Icc.mp hk
  apply (hm i).mpr
  refine ⟨hi,k,l,hk'.1,by omega,?_⟩
  rcases h with h|h
  · exact ⟨1,Or.inl rfl,h⟩
  · exact ⟨-1,Or.inr rfl,h⟩
#print axioms multi_rows_contact_card_all_cofactor
end Erdos287.FreeLayerLift
