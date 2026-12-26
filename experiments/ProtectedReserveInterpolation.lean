import JointSparseMassLoss
open scoped BigOperators
namespace Erdos287

/-- A finite sequence of completed masks need not have monotone
mass. A uniform step bound still guarantees a crossing near the
target when the endpoint masses bracket it. -/
theorem nonmonotone_mass_crossing (f:ℕ→ℚ) (n:ℕ) (z ε:ℚ)
    (hlo:f n≤z) (hhi:z≤f 0)
    (hstep:∀ i<n,|f (i+1)-f i|≤ε) (he:0≤ε) :
    ∃ i≤n, |f i-z|≤ε := by
  classical
  have hex:∃ i:ℕ,i≤n ∧ f i≤z:=⟨n,le_rfl,hlo⟩
  let i:=Nat.find hex
  have hi:i≤n ∧ f i≤z:=Nat.find_spec hex
  by_cases hi0:i=0
  · rw [hi0] at hi
    have hh:f 0=z:=le_antisymm hi.2 hhi
    exact ⟨0,Nat.zero_le _,by rw [hh,sub_self,abs_zero];exact he⟩
  · have hprev:z<f (i-1):=by
      by_contra! h
      exact Nat.find_min hex (show i-1 < i from by omega) ⟨by omega,h⟩
    have hstep':|f i-f (i-1)|≤ε:=by
      have h:=hstep (i-1) (by omega)
      rwa [show i-1+1=i by omega] at h
    refine ⟨i,hi.1,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hi.2)]
    have hh:= (abs_le.mp hstep').1
    linarith

/-- A baseline path changes one site at a time. If every baseline
can be completed by deleting at most J additional sites, then
the completed masses cannot jump by more than (J+1)/a. -/
theorem completed_mass_crossing (I:Finset ℕ) (V:ℕ→Finset ℕ) (n a J:ℕ)
    (ha:0<a) (hI:∀ d∈I,a≤d)
    (hV:∀ i≤n,V i⊆I)
    (hstep:∀ i<n,∃ d∈V i,V (i+1)=(V i).erase d)
    (OK:Finset ℕ→Prop)
    (hcomplete:∀ i≤n,∃ S⊆V i,OK S ∧ (V i\S).card≤J)
    (z:ℚ)
    (hhi:z+(J:ℚ)/a≤∑ d∈V 0,(1:ℚ)/d)
    (hlo:(∑ d∈V n,(1:ℚ)/d)≤z) :
    ∃ S⊆I,OK S ∧ |(∑ d∈S,(1:ℚ)/d)-z|≤((J+1:ℕ):ℚ)/a := by
  classical
  have hex:∀ i:ℕ,∃ S:Finset ℕ,i≤n→S⊆V i ∧ OK S ∧ (V i\S).card≤J:=by
    intro i
    by_cases hi:i≤n
    · obtain ⟨S,hS,hOK,hJ⟩:=hcomplete i hi
      exact ⟨S,fun _=>⟨hS,hOK,hJ⟩⟩
    · exact ⟨∅,fun hh=>False.elim (hi hh)⟩
  choose S hS using hex
  let f:=fun i=>∑ d∈S i,(1:ℚ)/d
  let b:=fun i=>∑ d∈V i,(1:ℚ)/d
  have hdiff:∀ i≤n,0≤b i-f i ∧ b i-f i≤(J:ℚ)/a:=by
    intro i hi
    exact sparse_mask_mass_loss (V i) (S i) a J ha (fun d hd=>hI d (hV i hi hd)) (hS i hi).1 (hS i hi).2.2
  have hstep':∀ i<n,|f (i+1)-f i|≤((J+1:ℕ):ℚ)/a:=by
    intro i hi
    obtain ⟨d,hd,he⟩:=hstep i hi
    have hh:=Finset.sum_erase_add (V i) (fun d:ℕ=>(1:ℚ)/d) hd
    have hb:b (i+1)+(1:ℚ)/d=b i:=by dsimp [b];rw [he];exact hh
    have hpos:0<(d:ℚ):=by exact_mod_cast ha.trans_le (hI d (hV i hi.le hd))
    have hbd:(1:ℚ)/d≤1/a:=one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hI d (hV i hi.le hd))
    have h0:=hdiff i hi.le
    have h1:=hdiff (i+1) (by omega)
    have hnon:0≤(1:ℚ)/d:=by positivity
    rw [abs_le,Nat.cast_add,Nat.cast_one,add_div]
    constructor <;> linarith
  have hflo:f n≤z:=by have hh:=hdiff n le_rfl;dsimp [b] at hh;linarith
  have hfhi:z≤f 0:=by have hh:=hdiff 0 (Nat.zero_le n);dsimp [b] at hh;linarith
  obtain ⟨i,hi,he⟩:=nonmonotone_mass_crossing f n z (((J+1:ℕ):ℚ)/a) hflo hfhi hstep' (by positivity)
  exact ⟨S i,(hS i hi).1.trans (hV i hi),(hS i hi).2.1,he⟩
#print axioms nonmonotone_mass_crossing
#print axioms completed_mass_crossing
end Erdos287
