import FrozenFreeQuantum
open scoped BigOperators
/-- At most Cd pairs of complementary divisors can have a given
positive distance d if B≤Ca². Map each to its positive quotient
difference, which determines its smaller endpoint uniquely. -/
theorem close_divisor_pairs_bound (S : Finset ℕ) (B a C d : ℕ)
    (hB : 0<B) (ha : 0<a) (hd : 0<d) (hBC : B≤C*a*a)
    (hS : ∀ n∈S,a≤n ∧ n∣B) :
    (S.filter (fun n=>n+d∈S)).card≤C*d := by
  classical
  let P := S.filter (fun n=>n+d∈S)
  let f : ℕ→ℕ := fun n=>B/n-B/(n+d)
  have hquot (n : ℕ) (hn : n∈P) :
      0<f n ∧ f n*(n*(n+d))=B*d := by
    obtain ⟨hnS,htS⟩ := Finset.mem_filter.mp hn
    obtain ⟨han,hnd⟩ := hS n hnS
    obtain ⟨hat,htd⟩ := hS (n+d) htS
    have h1 := Nat.div_mul_cancel hnd
    have h2 := Nat.div_mul_cancel htd
    have hnpos : 0<n := ha.trans_le han
    have htp : 0<n+d := by omega
    have hq : 0<B/(n+d) := Nat.div_pos (Nat.le_of_dvd hB htd) htp
    have hlt : B/(n+d)<B/n := by
      by_contra hh
      have h3 := Nat.mul_le_mul_right n (show B/n≤B/(n+d) by omega)
      have h4 := Nat.mul_lt_mul_of_pos_left (show n<n+d by omega) hq
      omega
    have he : f n*n*(n+d)=B*d := by
      dsimp [f]
      rw [Nat.sub_mul,Nat.sub_mul]
      have h3 : B / (n+d) * n * (n+d) = B*n := by
        rw [show B/(n+d)*n*(n+d)=B/(n+d)*(n+d)*n by ring,h2]
      rw [h1,h3,Nat.mul_add,Nat.add_sub_cancel_left]
    refine ⟨by dsimp [f]; omega,?_⟩
    rwa [←Nat.mul_assoc]
  have hf : Set.InjOn f (↑P:Set ℕ) := by
    intro n hn t ht he
    obtain ⟨hnp,hnq⟩ := hquot n hn
    obtain ⟨htp,htq⟩ := hquot t ht
    rw [←he] at htq
    have hprod := Nat.eq_of_mul_eq_mul_left hnp (hnq.trans htq.symm)
    have hnn : 0<n := ha.trans_le (hS n (Finset.mem_filter.mp hn).1).1
    have htt : 0<t := ha.trans_le (hS t (Finset.mem_filter.mp ht).1).1
    rcases lt_trichotomy n t with h|h|h
    · have hlt := Nat.mul_lt_mul_of_pos_left (show n+d<t+d by omega) hnn
      have hle := Nat.mul_le_mul_right (t+d) h.le
      omega
    · exact h
    · have hlt := Nat.mul_lt_mul_of_pos_left (show t+d<n+d by omega) htt
      have hle := Nat.mul_le_mul_right (n+d) h.le
      omega
  have hs : P.image f⊆Finset.Icc 1 (C*d) := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hp,he⟩ := hquot n hn
    have han := (hS n (Finset.mem_filter.mp hn).1).1
    have hbase := Nat.mul_le_mul han (show a≤n+d by omega)
    have h1 := Nat.mul_le_mul_left (f n) hbase
    have h2 := Nat.mul_le_mul_right d hBC
    have h3 : f n*(a*a)≤(C*d)*(a*a) := by
      calc
        _ ≤ f n*(n*(n+d)) := h1
        _ = B*d := he
        _ ≤ C*a*a*d := h2
        _ = _ := by ring
    have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos ha ha)
    exact Finset.mem_Icc.mpr ⟨hp,h4⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hf,Nat.card_Icc] at hh
  change P.card≤C*d
  omega
#print axioms close_divisor_pairs_bound
