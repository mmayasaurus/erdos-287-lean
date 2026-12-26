import ActualLocalRowNeutrality
import ActualOrdinaryPeeling
open Filter
open scoped BigOperators
namespace Erdos287

theorem ordinary_support_eq (A B:Finset ℕ) (M:ℕ) (R:Finset ℕ) (k:ℕ→ℕ)
    (p:ℕ) (hp:p.Prime) (hpM:p≤M) (hh:M<p*p) (hk:k p=1)
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M) :
    highSupportSites A B M R k (some p)=((A\B)∪(B\A)).filter (fun n=>p∣n) := by
  classical
  have he : (Nat.lcmUpto M).factorization p=1 := by
    rw [Nat.factorization_lcmUpto M hp]
    exact Nat.log_eq_one_iff'.mpr ⟨hpM,hh⟩
  ext n
  simp only [highSupportSites,Finset.mem_filter,hk,pow_one]
  constructor
  · rintro ⟨hn,h⟩
    have hn' := (Finset.mem_union.mp hn).elim
      (fun h=>hA n (Finset.mem_sdiff.mp h).1) (fun h=>hB n (Finset.mem_sdiff.mp h).1)
    have hd:n∣Nat.lcmUpto M := Finset.dvd_lcm (Finset.mem_Icc.mpr hn')
    have hs := (cleared_weight_support (Nat.lcmUpto M) n p 1 1 hp (Nat.lcmUpto_ne_zero M) hn'.1.ne' hd he (by decide) (by decide)).mp (by simpa using h)
    exact ⟨hn,by simpa using hs⟩
  · rintro ⟨hn,h⟩
    have hn' := (Finset.mem_union.mp hn).elim
      (fun h=>hA n (Finset.mem_sdiff.mp h).1) (fun h=>hB n (Finset.mem_sdiff.mp h).1)
    have hd:n∣Nat.lcmUpto M := Finset.dvd_lcm (Finset.mem_Icc.mpr hn')
    have hs := (cleared_weight_support (Nat.lcmUpto M) n p 1 1 hp (Nat.lcmUpto_ne_zero M) hn'.1.ne' hd he (by decide) (by decide)).mpr (by simpa using h)
    exact ⟨hn,by simpa using hs⟩

/-- A complete high-power row lies among the multiples of its smallest
active prime power, even when lower precision carries are present. -/
theorem high_cell_subset_multiples (A B:Finset ℕ) (M:ℕ) (R:Finset ℕ) (e k:ℕ→ℕ)
    (p:ℕ) (hp:p.Prime) (hkp:0<k p) (hke:k p≤e p)
    (he:(Nat.lcmUpto M).factorization p=e p)
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M) :
    highSupportSites A B M R k (some p)⊆
      (Finset.Icc 1 (M/(p^(e p-k p+1)))).image (fun j=>p^(e p-k p+1)*j) := by
  classical
  intro n hn
  obtain ⟨hn,hs⟩ := Finset.mem_filter.mp hn
  have hn' := (Finset.mem_union.mp hn).elim
      (fun h=>hA n (Finset.mem_sdiff.mp h).1) (fun h=>hB n (Finset.mem_sdiff.mp h).1)
  have hd:n∣Nat.lcmUpto M := Finset.dvd_lcm (Finset.mem_Icc.mpr hn')
  have hdiv := (cleared_weight_support (Nat.lcmUpto M) n p (e p) (k p) hp (Nat.lcmUpto_ne_zero M) hn'.1.ne' hd he hkp hke).mp hs
  obtain ⟨j,hj⟩ := hdiv
  have hp0:0<p^(e p-k p+1) := pow_pos hp.pos _
  refine Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨?_,?_⟩,hj.symm⟩
  · by_contra! h
    have h0:j=0:=by omega
    rw [h0,mul_zero] at hj
    omega
  · apply (Nat.le_div_iff_mul_le hp0).2
    rw [Nat.mul_comm,←hj]
    exact hn'.2

theorem row_certificate_of_classification {G:Type*} [AddCommGroup G]
    (A B C E:Finset ℕ) (w:ℕ→G) (M Q:ℕ)
    (F:Finset (Finset ℕ))
    (hc:F.biUnion id=C) (hd:(↑F:Set (Finset ℕ)).PairwiseDisjoint id)
    (h:∀ H∈F,signedDelta A B w H=0 ∧
      (H⊆E ∨ ((H⊆B\A ∨ H⊆A\B) ∧ Q*H.card≤M+Q))) :
    Nonempty (LocalRowCertificate A B C E w M Q) := by
  refine ⟨⟨F,hc,hd,fun H hH=>(h H hH).1,?_,?_⟩⟩
  · intro H hH ⟨i,hi,hiH⟩ ⟨j,hj,hjH⟩
    rcases (h H hH).2 with hE|⟨hside,_⟩
    · exact hE
    · rcases hside with hs|hs
      · exact ((Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp (hs hiH)).1).elim
      · exact ((Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp (hs hjH)).1).elim
  · intro H hH
    rcases (h H hH).2 with hE|⟨_,hb⟩
    · exact Or.inl hE
    · refine Or.inr ⟨H.card-1,by omega,?_⟩
      by_cases hh:H.card=0
      · simp [hh]
      · have he:H.card=(H.card-1)+1:=by omega
        conv at hb => lhs; rw [he,Nat.mul_add,Nat.mul_one]
        omega
#print axioms ordinary_support_eq
#print axioms high_cell_subset_multiples
#print axioms row_certificate_of_classification
end Erdos287
