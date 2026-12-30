import CompactBinaryPhase
import CompactCongruentRecurrence
namespace CompactWideRecurrence
set_option maxHeartbeats 0
open scoped BigOperators

/-- Only the two small anchor bases need an exponent period.
Pigeonhole over normalized bins and two residue coordinates. -/
theorem binary_phase_recurrence {ι:Type*} [Fintype ι] (p:ι→ℕ)
    (hp:∀ i,1<p i) (L:ℕ) (hP:∀ i,p i≤L) (R K:ℕ) (hR:0<R):
    ∃ n m:ℕ,n+K<m ∧ m≤((201*(Nat.log 2 L+2))^(Fintype.card ι)*R^2)*(K+1) ∧
       (∀ i,phaseBand (p i) n=phaseBand (p i) m ∧ phaseFine (p i) n=phaseFine (p i) m) ∧
       R∣(Nat.log 3 (2^m)-Nat.log 3 (2^n)) ∧
       R∣(Nat.log 5 (2^m)-Nat.log 5 (2^n)) := by
  classical
  let Q:ℕ:=(201*(Nat.log 2 L+2))^(Fintype.card ι)*R^2
  let bin (n:ℕ) (i:ι):Fin 201 × Fin (Nat.log 2 L+2):=
    (⟨phaseFine (p i) n,by
        have :=(phase_props (n:=n) (hp i)).2.2.2
        omega⟩,
     ⟨phaseBand (p i) n,by
        have h:=(phase_props (n:=n) (hp i)).2.1
        have hh:Nat.log 2 (p i)≤Nat.log 2 L:=Nat.log_mono_right (hP i)
        omega⟩)
  let f:Fin (Q+1)→((ι→Fin 201 × Fin (Nat.log 2 L+2)) × Fin R × Fin R):=fun n=>
    (bin (n*(K+1)),⟨Nat.log 3 (2^((n:ℕ)*(K+1)))%R,Nat.mod_lt _ hR⟩,⟨Nat.log 5 (2^((n:ℕ)*(K+1)))%R,Nat.mod_lt _ hR⟩)
  have hh:Fintype.card ((ι→Fin 201 × Fin (Nat.log 2 L+2)) × Fin R × Fin R)<Fintype.card (Fin (Q+1)):=by simp [Q,Fintype.card_fun,pow_two,Nat.mul_assoc]
  obtain ⟨a,b,hab,he⟩:=Fintype.exists_ne_map_eq_of_card_lt f hh
  have hordered:∃ a b:Fin (Q+1),a<b ∧ f a=f b:=by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  obtain ⟨a,b,hab,he⟩:=hordered
  have hab':(a:ℕ)<(b:ℕ):=hab
  have hB:(b:ℕ)≤Q:=by have :=b.isLt;omega
  have hmul:=Nat.mul_le_mul_right (K+1) (show (a:ℕ)+1≤(b:ℕ) by omega)
  let n:ℕ:=a*(K+1)
  let m:ℕ:=b*(K+1)
  have hnm:n≤m:=Nat.mul_le_mul_right _ hab'.le
  have hdiv (q:ℕ) (eq:Nat.log q (2^n)%R=Nat.log q (2^m)%R):R∣(Nat.log q (2^m)-Nat.log q (2^n)):=by
    have hle:Nat.log q (2^n)≤Nat.log q (2^m):=Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hnm)
    exact ⟨Nat.log q (2^m)/R-Nat.log q (2^n)/R,by have ha:=Nat.mod_add_div (Nat.log q (2^n)) R;have hb:=Nat.mod_add_div (Nat.log q (2^m)) R;have hc:=Nat.div_le_div_right (c:=R) hle;rw [Nat.mul_sub];omega⟩
  refine ⟨n,m,by dsimp [n,m];nlinarith, Nat.mul_le_mul_right _ hB,?_,?_,?_⟩
  · intro i
    exact ⟨congrArg (fun g:((ι→Fin 201 × Fin (Nat.log 2 L+2)) × Fin R × Fin R)=>(g.1 i).2.val) he,
      congrArg (fun g:((ι→Fin 201 × Fin (Nat.log 2 L+2)) × Fin R × Fin R)=>(g.1 i).1.val) he⟩
  · exact hdiv 3 (congrArg (fun g:((ι→Fin 201 × Fin (Nat.log 2 L+2)) × Fin R × Fin R)=>g.2.1.val) he)
  · exact hdiv 5 (congrArg (fun g:((ι→Fin 201 × Fin (Nat.log 2 L+2)) × Fin R × Fin R)=>g.2.2.val) he)

#print axioms binary_phase_recurrence
end CompactWideRecurrence
