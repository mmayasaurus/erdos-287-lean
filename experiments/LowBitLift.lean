module
public import Std
@[expose] public section
namespace Erdos287
/-- A linear measurement system that distinguishes the parity of every
coordinate also distinguishes every higher binary digit.  Integer linearity
under doubling is sufficient; this avoids any assumption of an inverse
over the rationals. -/
theorem lowBitLift {ι : Type u} {κ : Type v} (F : (ι → Int) → κ → Int)
    (hscale : ∀ v j, F (fun i => 2*v i) j = 2*F v j)
    (hparity : ∀ v, (∀ j, (2:Int) ∣ F v j) → ∀ i, (2:Int) ∣ v i)
    (b : Nat) (v : ι → Int) (h : ∀ j, (2:Int)^b ∣ F v j) :
    ∀ i, (2:Int)^b ∣ v i := by
  induction b generalizing v with
  | zero => simp
  | succ b ih =>
    have he : ∀ i, (2:Int) ∣ v i := hparity v (by
      intro j
      obtain ⟨a,ha⟩ := h j
      refine ⟨(2:Int)^b*a,?_⟩
      rw [ha,Int.pow_succ]
      simp [Int.mul_comm,Int.mul_left_comm])
    let w : ι → Int := fun i => v i / 2
    have hw : v = fun i => 2*w i := by
      funext i
      obtain ⟨a,ha⟩ := he i
      dsimp [w]
      omega
    have hd : ∀ j, (2:Int)^b ∣ F w j := by
      intro j
      have hh := h j
      rw [hw,hscale,Int.pow_succ] at hh
      obtain ⟨a,ha⟩ := hh
      refine ⟨a,?_⟩
      have hz : 2*F w j = 2*((2:Int)^b*a) := by rw [ha]; simp [Int.mul_comm,Int.mul_left_comm]
      omega
    intro i
    obtain ⟨a,ha⟩ := ih w hd i
    refine ⟨a,?_⟩
    rw [show v i=2*w i from congrFun hw i, ha, Int.pow_succ]
    simp [Int.mul_comm,Int.mul_left_comm]
#print axioms lowBitLift
end Erdos287
