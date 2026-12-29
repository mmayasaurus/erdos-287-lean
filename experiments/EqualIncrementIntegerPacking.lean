import EqualIncrementSupply
import ProtectedMultiplierPower
import ProtectedLCMDigit
open scoped BigOperators
namespace Erdos287

def equalPair (K j:ℕ) : ℕ×ℕ := (K/(2*j+1)*j,K/(j+1)*j)

theorem equal_pair_cast (K j:ℕ) (h1:2*j+1∣K) (h2:j+1∣K) :
    ((equalPair K j).1:ℚ)=(K:ℚ)*j/(2*j+1) ∧
    ((equalPair K j).2:ℚ)=(K:ℚ)*j/(j+1) := by
  constructor
  · change ((K/(2*j+1)*j:ℕ):ℚ)=(K:ℚ)*j/(2*j+1)
    have he : (((K/(2*j+1):ℕ):ℚ))*(2*(j:ℚ)+1)=K := by exact_mod_cast Nat.div_mul_cancel h1
    push_cast
    apply (eq_div_iff (by positivity : (2*(j:ℚ)+1)≠0)).mpr
    nlinarith only [he]
  · change ((K/(j+1)*j:ℕ):ℚ)=(K:ℚ)*j/(j+1)
    have he : (((K/(j+1):ℕ):ℚ))*((j:ℚ)+1)=K := by exact_mod_cast Nat.div_mul_cancel h2
    push_cast
    apply (eq_div_iff (by positivity : ((j:ℚ)+1)≠0)).mpr
    nlinarith only [he]

/-- Explicit arbitrary-size equal-increment supply. All 2N sites
are distinct, interior even integers of relative scale [K/3,K). -/
theorem equal_pair_scaled_packing (N s:ℕ) (hs:0 < s) :
    ∃ K:ℕ, 0 < K ∧ ∃ E:Finset (ℕ×ℕ), E.card=N ∧
      (↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)) ∧
      ∀ z∈E, 0 < z.1 ∧ K ≤ 3*z.1 ∧ 2*z.1 < K ∧ K ≤ 2*z.2 ∧ z.2 < K ∧
        2∣z.1 ∧ 2∣z.2 ∧ (1:ℚ)/z.1-1/z.2=1/K := by
  classical
  let D := Nat.lcmUpto (2*N+1)
  let K := 2*s*D
  have hK:0 < K := by dsimp [K,D]; exact Nat.mul_pos (Nat.mul_pos (by decide) hs) (Nat.lcmUpto_pos _)
  let E0 := Finset.Icc 1 N
  have hdiv : ∀ j∈E0, 2*j+1∣D ∧ j+1∣D := by
    intro j hj
    have hjN := Finset.mem_Icc.mp hj
    exact ⟨Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)⟩
  have hDdvd:D∣K := by dsimp [K]; exact dvd_mul_left _ _
  have hdK : ∀ j∈E0,2*j+1∣K ∧ j+1∣K := by
    intro j hj
    exact ⟨(hdiv j hj).1.trans hDdvd,(hdiv j hj).2.trans hDdvd⟩
  have hd : ∀ i∈E0,∀ j∈E0,i≠j →
      (equalPair K i).1≠(equalPair K j).1 ∧
      (equalPair K i).2≠(equalPair K j).2 ∧
      (equalPair K i).1≠(equalPair K j).2 ∧
      (equalPair K i).2≠(equalPair K j).1 := by
    intro i hi j hj hij
    have hi' : (1:ℚ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hj' : (1:ℚ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hh := equal_increment_rational_disjoint K i j (by exact_mod_cast hK) hi' hj'
      (by exact_mod_cast hij)
    dsimp at hh
    obtain ⟨hix,hiy⟩:=equal_pair_cast K i (hdK i hi).1 (hdK i hi).2
    obtain ⟨hjx,hjy⟩:=equal_pair_cast K j (hdK j hj).1 (hdK j hj).2
    rw [←hix,←hiy,←hjx,←hjy] at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2.1,by exact_mod_cast hh.2.2.1,by exact_mod_cast hh.2.2.2⟩
  have hinj : Set.InjOn (equalPair K) E0 := by
    intro i hi j hj he
    by_contra hne
    exact (hd i hi j hj hne).1 (congrArg Prod.fst he)
  let E := E0.image (equalPair K)
  refine ⟨K,hK,E,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    simp [E0]
  · intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
    have hij : i≠j := fun h=>hne (congrArg (equalPair K) h)
    obtain ⟨h1,h2,h3,h4⟩:=hd i hi j hj hij
    simp [Finset.disjoint_left,h1,h2,h3,h4]
  · intro z hz
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hz
    have hj' := (Finset.mem_Icc.mp hj).1
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=equal_increment_integer_family K j hK hj' (hdK j hj).1 (hdK j hj).2
    have hEven : ∀ d:ℕ,0 < d→d∣D→2∣K/d*j := by
      intro d hd hdD
      obtain ⟨v,hv⟩:=hdD
      have he:K=(2*s*v)*d := by dsimp [K]; rw [hv]; ring
      rw [he,Nat.mul_div_cancel _ hd]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 s) v) j
    exact ⟨h1,h2,h3,h4,h5,hEven _ (by omega) (hdiv j hj).1,
      hEven _ (by omega) (hdiv j hj).2,h6⟩

#print axioms equal_pair_scaled_packing
end Erdos287
