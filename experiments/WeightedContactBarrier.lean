import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- On integer template coordinates, retain d consecutive residues
out of a period P. Distances within a strip are below d and across
strips exceed P-d. This is the discrete periodic-strip obstruction
to arbitrary weighted contact-only templates. -/
theorem periodic_strip_distance (P d x y t : ℕ)
    (hd:0<d) (hP:d≤P) (hxy:x≤y)
    (hx:(x+t)%P<d) (hy:(y+t)%P<d) :
    y-x<d ∨ P-d<y-x := by
  have h1:=Nat.mod_add_div (x+t) P
  have h2:=Nat.mod_add_div (y+t) P
  let a:=(x+t)/P
  let b:=(y+t)/P
  have hab:a≤b:=Nat.div_le_div_right (by omega)
  by_cases he:a=b
  · left
    change (x+t)%P+P*a=x+t at h1
    change (y+t)%P+P*b=y+t at h2
    rw [he] at h1
    omega
  · right
    have hlt:a+1≤b:=by omega
    have hm:=Nat.mul_le_mul_left P hlt
    rw [Nat.mul_add,mul_one] at hm
    change (x+t)%P+P*a=x+t at h1
    change (y+t)%P+P*b=y+t at h2
    omega

/-- A family of strips retaining exactly d phase slots per vertex
has at least one member of weight ≥ d/P of total weight. The
counting premise is separate from the distance argument. -/
theorem weighted_phase_average {I:Type*} [DecidableEq I]
    (J:Finset I) (P d:ℕ) (w:I→ℚ) (mask:ℕ→I→Bool)
    (hP:0<P)
    (hcount:∀ i∈J,∑ t∈Finset.range P,(if mask t i then 1 else 0:ℚ)=d) :
    ∃ t<P,(d:ℚ)*(∑ i∈J,w i)≤(P:ℚ)*(∑ i∈J,if mask t i then w i else 0) := by
  have hsum:(∑ t∈Finset.range P,∑ i∈J,if mask t i then w i else 0)=
      (d:ℚ)*∑ i∈J,w i:=by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hh:=hcount i hi
    rw [←hh,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    split <;> simp
  by_contra! hn
  have h := Finset.sum_lt_sum (s:=Finset.range P)
    (f:=fun t=>(P:ℚ)*(∑ i∈J,if mask t i then w i else 0))
    (g:=fun _t=>(d:ℚ)*(∑ i∈J,w i))
    (fun t ht=>(hn t (Finset.mem_range.mp ht)).le)
    ⟨0,Finset.mem_range.mpr hP,hn 0 hP⟩
  rw [←Finset.mul_sum,hsum] at h
  simp at h

#print axioms periodic_strip_distance
#print axioms weighted_phase_average
end Erdos287
