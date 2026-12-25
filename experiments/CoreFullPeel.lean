import CoreActualResidue
open scoped BigOperators
namespace CoreFullPeel
open CoreActualResidue
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem menu0 : ∀ x4 y4 x8 y8 x19 y19 x29 y29 : Bool, ((if x4 then 20 else 0)+(if x8 then 6 else 0)+(if x19 then 17 else 0)+(if x29 then 25 else 0))%47=((if y4 then 20 else 0)+(if y8 then 6 else 0)+(if y19 then 17 else 0)+(if y29 then 25 else 0))%47 → x4=y4 ∧ x8=y8 ∧ x19=y19 ∧ x29=y29 := by decide +kernel
theorem row0 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 4=y 4 ∧ x 8=y 8 ∧ x 19=y 19 ∧ x 29=y 29 := by
  have h := actual_row_sums x y he 0
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 0 i≠0) = {4,8,19,29} := by decide +kernel
  rw [hset] at h
  have hw4 : rowWeight 0 4=20 := by decide +kernel
  have hw8 : rowWeight 0 8=6 := by decide +kernel
  have hw19 : rowWeight 0 19=17 := by decide +kernel
  have hw29 : rowWeight 0 29=25 := by decide +kernel
  simp only [show rp 0=47 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw4,hw8,hw19,hw29] at h
  apply menu0 (x 4) (y 4) (x 8) (y 8) (x 19) (y 19) (x 29) (y 29)
  omega
theorem menu3 : ∀ x14 y14 x32 y32 x37 y37 : Bool, ((if x14 then 19 else 0)+(if x32 then 6 else 0)+(if x37 then 28 else 0))%67=((if y14 then 19 else 0)+(if y32 then 6 else 0)+(if y37 then 28 else 0))%67 → x14=y14 ∧ x32=y32 ∧ x37=y37 := by decide +kernel
theorem row3 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 14=y 14 ∧ x 32=y 32 ∧ x 37=y 37 := by
  have h := actual_row_sums x y he 3
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 3 i≠0) = {14,32,37} := by decide +kernel
  rw [hset] at h
  have hw14 : rowWeight 3 14=19 := by decide +kernel
  have hw32 : rowWeight 3 32=6 := by decide +kernel
  have hw37 : rowWeight 3 37=28 := by decide +kernel
  simp only [show rp 3=67 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw14,hw32,hw37] at h
  apply menu3 (x 14) (y 14) (x 32) (y 32) (x 37) (y 37)
  omega
theorem menu4 : ∀ x1 y1 x18 y18 x35 y35 : Bool, ((if x1 then 18 else 0)+(if x18 then 10 else 0)+(if x35 then 58 else 0))%71=((if y1 then 18 else 0)+(if y18 then 10 else 0)+(if y35 then 58 else 0))%71 → x1=y1 ∧ x18=y18 ∧ x35=y35 := by decide +kernel
theorem row4 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 1=y 1 ∧ x 18=y 18 ∧ x 35=y 35 := by
  have h := actual_row_sums x y he 4
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 4 i≠0) = {1,18,35} := by decide +kernel
  rw [hset] at h
  have hw1 : rowWeight 4 1=18 := by decide +kernel
  have hw18 : rowWeight 4 18=10 := by decide +kernel
  have hw35 : rowWeight 4 35=58 := by decide +kernel
  simp only [show rp 4=71 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw1,hw18,hw35] at h
  apply menu4 (x 1) (y 1) (x 18) (y 18) (x 35) (y 35)
  omega
theorem menu6 : ∀ x21 y21 x39 y39 x45 y45 : Bool, ((if x21 then 45 else 0)+(if x39 then 43 else 0)+(if x45 then 33 else 0))%79=((if y21 then 45 else 0)+(if y39 then 43 else 0)+(if y45 then 33 else 0))%79 → x21=y21 ∧ x39=y39 ∧ x45=y45 := by decide +kernel
theorem row6 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 21=y 21 ∧ x 39=y 39 ∧ x 45=y 45 := by
  have h := actual_row_sums x y he 6
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 6 i≠0) = {21,39,45} := by decide +kernel
  rw [hset] at h
  have hw21 : rowWeight 6 21=45 := by decide +kernel
  have hw39 : rowWeight 6 39=43 := by decide +kernel
  have hw45 : rowWeight 6 45=33 := by decide +kernel
  simp only [show rp 6=79 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw21,hw39,hw45] at h
  apply menu6 (x 21) (y 21) (x 39) (y 39) (x 45) (y 45)
  omega
theorem menu7 : ∀ x5 y5 x22 y22 x27 y27 x43 y43 : Bool, ((if x5 then 21 else 0)+(if x22 then 71 else 0)+(if x27 then 52 else 0)+(if x43 then 15 else 0))%83=((if y5 then 21 else 0)+(if y22 then 71 else 0)+(if y27 then 52 else 0)+(if y43 then 15 else 0))%83 → x5=y5 ∧ x22=y22 ∧ x27=y27 ∧ x43=y43 := by decide +kernel
theorem row7 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 5=y 5 ∧ x 22=y 22 ∧ x 27=y 27 ∧ x 43=y 43 := by
  have h := actual_row_sums x y he 7
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 7 i≠0) = {5,22,27,43} := by decide +kernel
  rw [hset] at h
  have hw5 : rowWeight 7 5=21 := by decide +kernel
  have hw22 : rowWeight 7 22=71 := by decide +kernel
  have hw27 : rowWeight 7 27=52 := by decide +kernel
  have hw43 : rowWeight 7 43=15 := by decide +kernel
  simp only [show rp 7=83 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw5,hw22,hw27,hw43] at h
  apply menu7 (x 5) (y 5) (x 22) (y 22) (x 27) (y 27) (x 43) (y 43)
  omega
theorem menu8 : ∀ x6 y6 x13 y13 x30 y30 x36 y36 : Bool, ((if x6 then 67 else 0)+(if x13 then 71 else 0)+(if x30 then 78 else 0)+(if x36 then 79 else 0))%89=((if y6 then 67 else 0)+(if y13 then 71 else 0)+(if y30 then 78 else 0)+(if y36 then 79 else 0))%89 → x6=y6 ∧ x13=y13 ∧ x30=y30 ∧ x36=y36 := by decide +kernel
theorem row8 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 6=y 6 ∧ x 13=y 13 ∧ x 30=y 30 ∧ x 36=y 36 := by
  have h := actual_row_sums x y he 8
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 8 i≠0) = {6,13,30,36} := by decide +kernel
  rw [hset] at h
  have hw6 : rowWeight 8 6=67 := by decide +kernel
  have hw13 : rowWeight 8 13=71 := by decide +kernel
  have hw30 : rowWeight 8 30=78 := by decide +kernel
  have hw36 : rowWeight 8 36=79 := by decide +kernel
  simp only [show rp 8=89 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw6,hw13,hw30,hw36] at h
  apply menu8 (x 6) (y 6) (x 13) (y 13) (x 30) (y 30) (x 36) (y 36)
  omega
theorem menu9 : ∀ x17 y17 x34 y34 x40 y40 : Bool, ((if x17 then 58 else 0)+(if x34 then 85 else 0)+(if x40 then 43 else 0))%97=((if y17 then 58 else 0)+(if y34 then 85 else 0)+(if y40 then 43 else 0))%97 → x17=y17 ∧ x34=y34 ∧ x40=y40 := by decide +kernel
theorem row9 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 17=y 17 ∧ x 34=y 34 ∧ x 40=y 40 := by
  have h := actual_row_sums x y he 9
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 9 i≠0) = {17,34,40} := by decide +kernel
  rw [hset] at h
  have hw17 : rowWeight 9 17=58 := by decide +kernel
  have hw34 : rowWeight 9 34=85 := by decide +kernel
  have hw40 : rowWeight 9 40=43 := by decide +kernel
  simp only [show rp 9=97 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw17,hw34,hw40] at h
  apply menu9 (x 17) (y 17) (x 34) (y 34) (x 40) (y 40)
  omega
theorem menu10 : ∀ x2 y2 x9 y9 x31 y31 x38 y38 : Bool, ((if x2 then 34 else 0)+(if x9 then 26 else 0)+(if x31 then 44 else 0)+(if x38 then 13 else 0))%103=((if y2 then 34 else 0)+(if y9 then 26 else 0)+(if y31 then 44 else 0)+(if y38 then 13 else 0))%103 → x2=y2 ∧ x9=y9 ∧ x31=y31 ∧ x38=y38 := by decide +kernel
theorem row10 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 2=y 2 ∧ x 9=y 9 ∧ x 31=y 31 ∧ x 38=y 38 := by
  have h := actual_row_sums x y he 10
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 10 i≠0) = {2,9,31,38} := by decide +kernel
  rw [hset] at h
  have hw2 : rowWeight 10 2=34 := by decide +kernel
  have hw9 : rowWeight 10 9=26 := by decide +kernel
  have hw31 : rowWeight 10 31=44 := by decide +kernel
  have hw38 : rowWeight 10 38=13 := by decide +kernel
  simp only [show rp 10=103 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw2,hw9,hw31,hw38] at h
  apply menu10 (x 2) (y 2) (x 9) (y 9) (x 31) (y 31) (x 38) (y 38)
  omega
theorem menu11 : ∀ x3 y3 x11 y11 x33 y33 : Bool, ((if x3 then 71 else 0)+(if x11 then 27 else 0)+(if x33 then 61 else 0))%107=((if y3 then 71 else 0)+(if y11 then 27 else 0)+(if y33 then 61 else 0))%107 → x3=y3 ∧ x11=y11 ∧ x33=y33 := by decide +kernel
theorem row11 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 3=y 3 ∧ x 11=y 11 ∧ x 33=y 33 := by
  have h := actual_row_sums x y he 11
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 11 i≠0) = {3,11,33} := by decide +kernel
  rw [hset] at h
  have hw3 : rowWeight 11 3=71 := by decide +kernel
  have hw11 : rowWeight 11 11=27 := by decide +kernel
  have hw33 : rowWeight 11 33=61 := by decide +kernel
  simp only [show rp 11=107 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw3,hw11,hw33] at h
  apply menu11 (x 3) (y 3) (x 11) (y 11) (x 33) (y 33)
  omega
theorem menu12 : ∀ x12 y12 x20 y20 x40 y40 x46 y46 : Bool, ((if x12 then 82 else 0)+(if x20 then 87 else 0)+(if x40 then 41 else 0)+(if x46 then 12 else 0))%109=((if y12 then 82 else 0)+(if y20 then 87 else 0)+(if y40 then 41 else 0)+(if y46 then 12 else 0))%109 → x12=y12 ∧ x20=y20 ∧ x40=y40 ∧ x46=y46 := by decide +kernel
theorem row12 (x y : Fin 47→Bool) (he : mass x=mass y)  :
    x 12=y 12 ∧ x 20=y 20 ∧ x 40=y 40 ∧ x 46=y 46 := by
  have h := actual_row_sums x y he 12
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 12 i≠0) = {12,20,40,46} := by decide +kernel
  rw [hset] at h
  have hw12 : rowWeight 12 12=82 := by decide +kernel
  have hw20 : rowWeight 12 20=87 := by decide +kernel
  have hw40 : rowWeight 12 40=41 := by decide +kernel
  have hw46 : rowWeight 12 46=12 := by decide +kernel
  simp only [show rp 12=109 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw12,hw20,hw40,hw46] at h
  apply menu12 (x 12) (y 12) (x 20) (y 20) (x 40) (y 40) (x 46) (y 46)
  omega
theorem menu2 : ∀ x15 y15 x25 y25 x41 y41 x44 y44 : Bool, ((if x15 then 37 else 0)+(if x25 then 16 else 0)+(if x41 then 55 else 0)+(if x44 then 48 else 0))%59=((if y15 then 37 else 0)+(if y25 then 16 else 0)+(if y41 then 55 else 0)+(if y44 then 48 else 0))%59 → x15=y15 ∧ x25=y25 ∧ x41=y41 ∧ x44=y44 := by decide +kernel
theorem row2 (x y : Fin 47→Bool) (he : mass x=mass y) (h9 : x 9=y 9) :
    x 15=y 15 ∧ x 25=y 25 ∧ x 41=y 41 ∧ x 44=y 44 := by
  have h := actual_row_sums x y he 2
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 2 i≠0) = {9,15,25,41,44} := by decide +kernel
  rw [hset] at h
  have hw9 : rowWeight 2 9=42 := by decide +kernel
  have hw15 : rowWeight 2 15=37 := by decide +kernel
  have hw25 : rowWeight 2 25=16 := by decide +kernel
  have hw41 : rowWeight 2 41=55 := by decide +kernel
  have hw44 : rowWeight 2 44=48 := by decide +kernel
  simp only [show rp 2=59 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw9,hw15,hw25,hw41,hw44] at h
  rw [h9] at h
  apply menu2 (x 15) (y 15) (x 25) (y 25) (x 41) (y 41) (x 44) (y 44)
  omega
theorem menu5 : ∀ x7 y7 x23 y23 x26 y26 : Bool, ((if x7 then 29 else 0)+(if x23 then 64 else 0)+(if x26 then 8 else 0))%73=((if y7 then 29 else 0)+(if y23 then 64 else 0)+(if y26 then 8 else 0))%73 → x7=y7 ∧ x23=y23 ∧ x26=y26 := by decide +kernel
theorem row5 (x y : Fin 47→Bool) (he : mass x=mass y) (h45 : x 45=y 45) :
    x 7=y 7 ∧ x 23=y 23 ∧ x 26=y 26 := by
  have h := actual_row_sums x y he 5
  rw [zero_positions_removed x,zero_positions_removed y] at h
  have hset : (Finset.univ.filter fun i : Fin 47=>rowWeight 5 i≠0) = {7,23,26,45} := by decide +kernel
  rw [hset] at h
  have hw7 : rowWeight 5 7=29 := by decide +kernel
  have hw23 : rowWeight 5 23=64 := by decide +kernel
  have hw26 : rowWeight 5 26=8 := by decide +kernel
  have hw45 : rowWeight 5 45=28 := by decide +kernel
  simp only [show rp 5=73 from by decide] at h
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw7,hw23,hw26,hw45] at h
  rw [h45] at h
  apply menu5 (x 7) (y 7) (x 23) (y 23) (x 26) (y 26)
  omega
theorem residual_menu : ∀ x0 y0 x10 y10 x16 y16 x24 y24 x28 y28 x42 y42 : Bool, (if x0 then (13969410:ℕ) else 0)+(if x10 then (5423418:ℕ) else 0)+(if x16 then (4304300:ℕ) else 0)+(if x24 then (2412300:ℕ) else 0)+(if x28 then (2061675:ℕ) else 0)+(if x42 then (1205204:ℕ) else 0)=(if y0 then (13969410:ℕ) else 0)+(if y10 then (5423418:ℕ) else 0)+(if y16 then (4304300:ℕ) else 0)+(if y24 then (2412300:ℕ) else 0)+(if y28 then (2061675:ℕ) else 0)+(if y42 then (1205204:ℕ) else 0) → x0=y0 ∧ x10=y10 ∧ x16=y16 ∧ x24=y24 ∧ x28=y28 ∧ x42=y42 := by decide +kernel

/-- The exact mass equality determines every bit of this actual
47-switch core after the two peeling phases and six-bit residual. -/
theorem mass_injective : Function.Injective mass := by
  intro x y he
  obtain ⟨h4,h8,h19,h29⟩ := row0 x y he
  obtain ⟨h14,h32,h37⟩ := row3 x y he
  obtain ⟨h1,h18,h35⟩ := row4 x y he
  obtain ⟨h21,h39,h45⟩ := row6 x y he
  obtain ⟨h5,h22,h27,h43⟩ := row7 x y he
  obtain ⟨h6,h13,h30,h36⟩ := row8 x y he
  obtain ⟨h17,h34,h40⟩ := row9 x y he
  obtain ⟨h2,h9,h31,h38⟩ := row10 x y he
  obtain ⟨h3,h11,h33⟩ := row11 x y he
  obtain ⟨h12,h20,_,h46⟩ := row12 x y he
  obtain ⟨h15,h25,h41,h44⟩ := row2 x y he h9
  obtain ⟨h7,h23,h26⟩ := row5 x y he h45
  let S : Finset (Fin 47) := {0,10,16,24,28,42}
  have ho : ∀ i : Fin 47, i ∉ S → x i=y i := by
    intro i hi
    fin_cases i <;> first | contradiction | assumption | (exfalso; exact hi (by decide))
  have hx : (∑ i ∈ S, (if x i then (1:ℚ)/(pairDen i:ℚ) else 0)) =
      ∑ i ∈ S, (if y i then (1:ℚ)/(pairDen i:ℚ) else 0) := by
    have h0 : (∑ i : Fin 47, ((if x i then (1:ℚ)/(pairDen i:ℚ) else 0) -
      (if y i then (1:ℚ)/(pairDen i:ℚ) else 0))) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr he
    have h1 : (∑ i ∈ S, ((if x i then (1:ℚ)/(pairDen i:ℚ) else 0) -
      (if y i then (1:ℚ)/(pairDen i:ℚ) else 0))) = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      · exact h0
      · intro i hi hni
        rw [ho i hni,sub_self]
    rw [Finset.sum_sub_distrib] at h1
    exact sub_eq_zero.mp h1
  have scaled (z : Fin 47→Bool) :
      (977299923600:ℚ)*(∑ i ∈ S, if z i then (1:ℚ)/(pairDen i:ℚ) else 0) =
      (∑ i ∈ S, if z i then (977299923600:ℚ)/(pairDen i:ℚ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs
    · exact mul_one_div _ _
    · simp
  have hscaled := congrArg (fun n : ℚ => (977299923600:ℚ)*n) hx
  rw [scaled x,scaled y] at hscaled
  have hw0 : (977299923600:ℚ)/(pairDen 0:ℚ)=13969410 := by decide +kernel
  have hw10 : (977299923600:ℚ)/(pairDen 10:ℚ)=5423418 := by decide +kernel
  have hw16 : (977299923600:ℚ)/(pairDen 16:ℚ)=4304300 := by decide +kernel
  have hw24 : (977299923600:ℚ)/(pairDen 24:ℚ)=2412300 := by decide +kernel
  have hw28 : (977299923600:ℚ)/(pairDen 28:ℚ)=2061675 := by decide +kernel
  have hw42 : (977299923600:ℚ)/(pairDen 42:ℚ)=1205204 := by decide +kernel
  simp (disch := decide) only [S,Finset.sum_insert,Finset.sum_singleton,hw0,hw10,hw16,hw24,hw28,hw42] at hscaled
  have hn : (if x 0 then (13969410:ℕ) else 0)+(if x 10 then (5423418:ℕ) else 0)+(if x 16 then (4304300:ℕ) else 0)+(if x 24 then (2412300:ℕ) else 0)+(if x 28 then (2061675:ℕ) else 0)+(if x 42 then (1205204:ℕ) else 0)=(if y 0 then (13969410:ℕ) else 0)+(if y 10 then (5423418:ℕ) else 0)+(if y 16 then (4304300:ℕ) else 0)+(if y 24 then (2412300:ℕ) else 0)+(if y 28 then (2061675:ℕ) else 0)+(if y 42 then (1205204:ℕ) else 0) := by
    push_cast
    norm_cast at hscaled
    simpa only [add_assoc] using hscaled
  obtain ⟨h0,h10,h16,h24,h28,h42⟩ := residual_menu (x 0) (y 0) (x 10) (y 10) (x 16) (y 16) (x 24) (y 24) (x 28) (y 28) (x 42) (y 42) hn
  funext i
  fin_cases i <;> assumption

#print axioms mass_injective
end CoreFullPeel
