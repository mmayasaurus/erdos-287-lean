module
public import BlockCancellation
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Erdos287

/-- A triple of distinct denominators with both gaps at most two
    never cancels any power of two in its reduced reciprocal sum. -/
theorem triple_two_no_cancel (a g h : Nat)
    (ha : 0 < a) (hg : 0 < g ∧ g ≤ 2) (hh : 0 < h ∧ h ≤ 2) :
    (unitSum [a,a+g,a+g+h]).den.factorization 2 =
      (listLCM [a,a+g,a+g+h]).factorization 2 := by
  let xs := [a,a+g,a+g+h]
  let L := listLCM xs
  let R := (unitSum xs).den
  let E := L.factorization 2
  have hpos : ∀ d ∈ xs, 0 < d := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hn : xs.Nodup := by
    simp [xs]
    omega
  have hL := listLCM_pos xs hpos
  have hR := reduced_den_divides_common_multiple xs L hL hpos (fun d hd => dvd_listLCM xs d hd)
  have hle := (Nat.factorization_prime_le_iff_dvd (unitSum xs).den_nz hL.ne').2 hR 2 Nat.prime_two
  change R.factorization 2 = E
  by_contra hne
  have hc : (unitSum xs).den.factorization 2 < (listLCM xs).factorization 2 := by
    change R.factorization 2 < E
    change R.factorization 2 ≤ E at hle
    omega
  obtain ⟨d,hd,e,he,hde,hdq,heq⟩ := cancellation_has_two_sites xs 2 Nat.prime_two hpos hn hc
  have hE : 0 < E := by change R.factorization 2 < E at hc; omega
  change 2^E ∣ d at hdq
  change 2^E ∣ e at heq
  have hnot : ∀ v ∈ xs, ¬ 2^(E+1) ∣ v := by
    intro v hv h
    have hdvd : 2^(E+1) ∣ L := Nat.dvd_trans h (dvd_listLCM xs v hv)
    have hef := (Nat.prime_two.pow_dvd_iff_le_factorization hL.ne').1 hdvd
    change E+1 ≤ E at hef
    omega
  have hqspan : 2^E ≤ 4 := by
    have hqpos : 0 < 2^E := Nat.pow_pos (by decide)
    obtain ⟨i,hi⟩ := hdq
    obtain ⟨j,hj⟩ := heq
    have hds : a ≤ d ∧ d ≤ a+g+h := by
      simp [xs] at hd
      rcases hd with rfl | rfl | rfl <;> omega
    have hes : a ≤ e ∧ e ≤ a+g+h := by
      simp [xs] at he
      rcases he with rfl | rfl | rfl <;> omega
    by_cases hlt : i < j
    · have hm := Nat.mul_le_mul_left (2^E) (show i+1 ≤ j by omega)
      rw [Nat.mul_add,Nat.mul_one,← hi,← hj] at hm
      omega
    · have hgt : j < i := by
        by_contra hn
        have hi' : i=j := by omega
        exact hde (by rw [hi,hj,hi'])
      have hm := Nat.mul_le_mul_left (2^E) (show j+1 ≤ i by omega)
      rw [Nat.mul_add,Nat.mul_one,← hi,← hj] at hm
      omega
  have hE2 : E ≤ 2 := by
    by_contra h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ E by omega)
    norm_num at hp
    omega
  have han := hnot a (by simp [xs])
  have hbn := hnot (a+g) (by simp [xs])
  have hcn := hnot (a+g+h) (by simp [xs])
  have hcases : E=1 ∨ E=2 := by omega
  rcases hcases with h1 | h2
  · rw [h1] at hdq heq han hbn hcn
    norm_num [Nat.dvd_iff_mod_eq_zero] at hdq heq han hbn hcn
    simp [xs] at hd he
    rcases hd with hd | hd | hd <;>
      rcases he with he | he | he <;>
      subst d <;> subst e <;> omega
  · rw [h2] at hdq heq han hbn hcn
    norm_num [Nat.dvd_iff_mod_eq_zero] at hdq heq han hbn hcn
    simp [xs] at hd he
    rcases hd with hd | hd | hd <;>
      rcases he with he | he | he <;>
      subst d <;> subst e <;> omega

theorem triple_loss_div_three (a g h : Nat)
    (ha : 0 < a) (hg : 0 < g ∧ g ≤ 2) (hh : 0 < h ∧ h ≤ 2) :
    listLCM [a,a+g,a+g+h] / (unitSum [a,a+g,a+g+h]).den ∣ 3 := by
  let xs := [a,a+g,a+g+h]
  let L := listLCM xs
  let R := (unitSum xs).den
  have hpos : ∀ d ∈ xs, 0 < d := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hn : xs.Nodup := by simp [xs]; omega
  have hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+4 := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have loss := block_cancellation_loss xs a 4 hpos hn hspan
  change L/R ∣ 12 at loss
  have hL := listLCM_pos xs hpos
  have hr := reduced_den_divides_common_multiple xs L hL hpos (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < L/R := Nat.div_pos (Nat.le_of_dvd hL hr) (unitSum xs).den_pos
  have hf := triple_two_no_cancel a g h ha hg hh
  change R.factorization 2 = L.factorization 2 at hf
  have hn2 : ¬ 2 ∣ L/R := by
    intro h
    have hv := (Nat.prime_two.dvd_iff_one_le_factorization hQ.ne').1 h
    rw [Nat.factorization_div hr] at hv
    change 1 ≤ L.factorization 2 - R.factorization 2 at hv
    omega
  have h12 := Nat.le_of_dvd (by decide : 0 < 12) loss
  have hcases : L/R = 1 ∨ L/R = 3 := by
    have hqne : L/R % 2 ≠ 0 := by intro h; exact hn2 (Nat.dvd_iff_mod_eq_zero.mpr h)
    obtain ⟨j,hj⟩ := loss
    have hjp : 0 < j := by
      by_contra h
      have hz : j=0 := by omega
      rw [hz,Nat.mul_zero] at hj
      contradiction
    have hjle : j ≤ 12 := by
      have hmul := Nat.mul_le_mul_right j (show 1 ≤ L/R by omega)
      omega
    have hodd : L/R = 1 ∨ L/R = 3 ∨ L/R = 5 ∨ L/R = 7 ∨ L/R = 9 ∨ L/R = 11 := by omega
    rcases hodd with h | h | h | h | h | h <;> rw [h] at hj <;> omega
  rcases hcases with hq | hq <;> change L/R ∣ 3 <;> rw [hq] ; decide

theorem terminal_triple_cover (pre : List Nat) (a g h : Nat)
    (ha : 0 < a) (hg : 0 < g ∧ g ≤ 2) (hh : 0 < h ∧ h ≤ 2)
    (hpre : ∀ d ∈ pre, 0 < d)
    (hs : unitSum (pre++[a,a+g,a+g+h]) = 1) :
    listLCM [a,a+g,a+g+h] ∣ listLCM pre * 3 := by
  let xs := [a,a+g,a+g+h]
  let L := listLCM xs
  let R := (unitSum xs).den
  have hpos : ∀ d ∈ xs, 0 < d := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  have hRpre : R ∣ listLCM pre := by
    change (unitSum xs).den ∣ listLCM pre
    rw [← split_reduced_den_equal pre xs hs]
    exact reduced_den_divides_common_multiple pre _ (listLCM_pos pre hpre)
      hpre (fun d hd => dvd_listLCM pre d hd)
  have hLoss := triple_loss_div_three a g h ha hg hh
  have hprod := Nat.mul_dvd_mul hRpre hLoss
  change R*(L/R) ∣ _ at hprod
  rw [Nat.mul_comm R (L/R), Nat.div_mul_cancel hRL] at hprod
  exact hprod

/-- Cancellation of three requires mixed gaps and both outer sites
    to carry a factor of three. -/
theorem triple_loss_three_requires (a g h : Nat)
    (ha : 0 < a) (hg : 0 < g ∧ g ≤ 2) (hh : 0 < h ∧ h ≤ 2)
    (hloss : 3 ∣ listLCM [a,a+g,a+g+h] / (unitSum [a,a+g,a+g+h]).den) :
    g+h=3 ∧ a%3=0 := by
  let xs := [a,a+g,a+g+h]
  let L := listLCM xs
  let R := (unitSum xs).den
  have hpos : ∀ d ∈ xs, 0 < d := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hn : xs.Nodup := by simp [xs]; omega
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < L/R := Nat.div_pos (Nat.le_of_dvd hL hRL) (unitSum xs).den_pos
  have hv := (Nat.prime_three.dvd_iff_one_le_factorization hQ.ne').1 hloss
  rw [Nat.factorization_div hRL] at hv
  change 1 ≤ L.factorization 3 - R.factorization 3 at hv
  have hc : (unitSum xs).den.factorization 3 < (listLCM xs).factorization 3 := by
    change R.factorization 3 < L.factorization 3
    omega
  obtain ⟨d,hd,e,he,hne,hqd,hqe⟩ := cancellation_has_two_sites xs 3 Nat.prime_three hpos hn hc
  have hpow : 3 ∣ 3^(listLCM xs).factorization 3 := by
    rw [← pow_one 3]
    apply pow_dvd_pow
    change 1 ≤ L.factorization 3
    omega
  have h3d := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hpow hqd)
  have h3e := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hpow hqe)
  simp [xs] at hd he
  rcases hd with hd | hd | hd <;>
    rcases he with he | he | he <;>
    subst d <;> subst e <;> omega

theorem triple_loss_three_mod_nine (a g h : Nat)
    (ha : 0 < a) (hg : 0 < g ∧ g ≤ 2) (hh : 0 < h ∧ h ≤ 2)
    (hloss : 3 ∣ listLCM [a,a+g,a+g+h] / (unitSum [a,a+g,a+g+h]).den) :
    g+h=3 ∧ a%9=3 := by
  let xs := [a,a+g,a+g+h]
  let L := listLCM xs
  let R := (unitSum xs).den
  let E := L.factorization 3
  have hpos : ∀ d ∈ xs, 0 < d := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hn : xs.Nodup := by simp [xs]; omega
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < L/R := Nat.div_pos (Nat.le_of_dvd hL hRL) (unitSum xs).den_pos
  have hv := (Nat.prime_three.dvd_iff_one_le_factorization hQ.ne').1 hloss
  rw [Nat.factorization_div hRL] at hv
  change 1 ≤ E - R.factorization 3 at hv
  have hc : R.factorization 3 < E := by omega
  have hE : 0 < E := by omega
  have hE1 : E = 1 := by
    by_contra hn
    have hbig : 4 < 3^E := by
      have ht := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ E by omega)
      norm_num at ht
      omega
    have hs := large_top_prime_survives xs a 4 3 Nat.prime_three hpos (by simp [xs];omega)
      (by intro d hd; simp [xs] at hd; rcases hd with rfl | rfl | rfl <;> omega)
      (by change 4 < 3^E; exact hbig) (by exact hE)
    change R.factorization 3 = E at hs
    omega
  have hno9 : ∀ d ∈ xs, ¬9 ∣ d := by
    intro d hd h
    have h9 : 3^2 ∣ L := Nat.dvd_trans h (dvd_listLCM xs d hd)
    have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hL.ne').1 h9
    change 2 ≤ E at hval
    omega
  obtain ⟨hgap,ha3⟩ := triple_loss_three_requires a g h ha hg hh hloss
  have h1 := hno9 a (by simp [xs])
  have h2 := hno9 (a+g+h) (by simp [xs])
  rw [Nat.dvd_iff_mod_eq_zero] at h1 h2
  exact ⟨hgap,by omega⟩

theorem triple_full_lcm_generic (a g h : Nat)
    (ha : 0 < a) (hg : 0 < g ∧ g ≤ 2) (hh : 0 < h ∧ h ≤ 2)
    (hnot : ¬ (g+h=3 ∧ a%9=3)) :
    (unitSum [a,a+g,a+g+h]).den = listLCM [a,a+g,a+g+h] := by
  let xs := [a,a+g,a+g+h]
  let L := listLCM xs
  let R := (unitSum xs).den
  have hpos : ∀ d ∈ xs, 0 < d := by
    intro d hd
    simp [xs] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  have hd := triple_loss_div_three a g h ha hg hh
  have h3 : ¬ 3 ∣ L/R := fun h => hnot (triple_loss_three_mod_nine a g _ ha hg hh h)
  have hcases := (Nat.dvd_prime Nat.prime_three).mp hd
  change L/R = 1 ∨ L/R = 3 at hcases
  rcases hcases with h1 | h2
  · have h := Nat.div_mul_cancel hRL
    rw [h1,Nat.one_mul] at h
    exact h
  · exact (h3 (by rw [h2])).elim

#print axioms triple_full_lcm_generic
#print axioms triple_loss_three_mod_nine
#print axioms triple_loss_three_requires
#print axioms terminal_triple_cover
#print axioms triple_loss_div_three
#print axioms triple_two_no_cancel
end Erdos287
