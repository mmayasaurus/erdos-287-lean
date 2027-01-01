import Mathlib.Tactic
namespace Erdos287.CompactPole
def groupMoment (G bs T : ℚ) : ℚ :=
  let u : ℚ := 1/100000
  let eta : ℚ := 1/10000000
  G*(1+u)/(T*(1-u)*(1-eta)) +
    (2/bs+3/10000+u)*(1+u)*(1+eta)/((1-u)^2*(1-eta)^2)

/-- Even under the relaxed upper ratio 3.718282, larger cyclic graphs
cannot meet the stated moment budget at these target values of T. -/
theorem group26_size_cap (G d:ℚ) (hpos:0<d)
    (hgeom:G/d<3718282/1000000)
    (hmoment:groupMoment G (5399/10000) 2750<G/d) : G<38 := by
  by_contra! h
  have hbound : (3718282/1000000:ℚ) < groupMoment 38 (5399/10000) 2750 := by
    norm_num [groupMoment]
  have hmono : groupMoment 38 (5399/10000) 2750 ≤ groupMoment G (5399/10000) 2750 := by
    unfold groupMoment
    dsimp
    gcongr
  exact (not_lt_of_ge (hbound.le.trans hmono)) (hmoment.trans hgeom)

theorem group145_size_cap (G d:ℚ) (hpos:0<d)
    (hgeom:G/d<3718282/1000000)
    (hmoment:groupMoment G (53835/100000) 59000<G/d) : G<166 := by
  by_contra! h
  have hbound : (3718282/1000000:ℚ) < groupMoment 166 (53835/100000) 59000 := by
    norm_num [groupMoment]
  have hmono : groupMoment 166 (53835/100000) 59000 ≤ groupMoment G (53835/100000) 59000 := by
    unfold groupMoment
    dsimp
    gcongr
  exact (not_lt_of_ge (hbound.le.trans hmono)) (hmoment.trans hgeom)

/-- For the chosen budgets, the small integer group search is exhaustive
even with the geometry relaxed to G/d < 3.718282. -/
theorem group26_search (G d:ℕ) (hG:G<38) (hd:0<d) (hdG:d≤G)
    (hgeom:1000000*G<3718282*d)
    (hm:groupMoment G (5399/10000) 2750<(G:ℚ)/d) : G=26 ∧ d=7 := by
  have hlow:(3704811:ℚ)/1000000 < (G:ℚ)/d := by
    have hbase:(3704811:ℚ)/1000000 < groupMoment 0 (5399/10000) 2750 := by norm_num [groupMoment]
    have hmono:groupMoment 0 (5399/10000) 2750≤groupMoment G (5399/10000) 2750 := by
      unfold groupMoment
      dsimp
      gcongr
      exact_mod_cast Nat.zero_le G
    exact hbase.trans (hmono.trans_lt hm)
  have hl : 3704811*d<1000000*G := by exact_mod_cast (show (3704811:ℚ)*d<1000000*G from by
    have hc := (lt_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<d)).mp hlow
    linarith)
  have hdlt:d<11 := by omega
  interval_cases d <;> omega

theorem group145_search (G d:ℕ) (hG:G<166) (hd:0<d) (hdG:d≤G)
    (hgeom:1000000*G<3718282*d)
    (hm:groupMoment G (53835/100000) 59000<(G:ℚ)/d) : G=145 ∧ d=39 := by
  have hlow:(3715477:ℚ)/1000000 < (G:ℚ)/d := by
    have hbase:(3715477:ℚ)/1000000 < groupMoment 0 (53835/100000) 59000 := by norm_num [groupMoment]
    have hmono:groupMoment 0 (53835/100000) 59000≤groupMoment G (53835/100000) 59000 := by
      unfold groupMoment
      dsimp
      gcongr
      exact_mod_cast Nat.zero_le G
    exact hbase.trans (hmono.trans_lt hm)
  have hdlt:d<45 := by
    have hc:(3715477:ℚ)/1000000*d<G := (lt_div_iff₀ (by exact_mod_cast hd)).mp hlow
    have hGq:(G:ℚ)<166 := by exact_mod_cast hG
    have hdn: (d:ℚ)<45 := by linarith
    exact_mod_cast hdn
  -- Use the narrow interval of possible rational slopes to restrict G.
  have hl : 3715477*d<1000000*G := by exact_mod_cast (show (3715477:ℚ)*d<1000000*G from by
    have hc := (lt_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<d)).mp hlow
    linarith)
  interval_cases d <;> omega

#print axioms group26_search
#print axioms group145_search
#print axioms group26_size_cap
#print axioms group145_size_cap
end Erdos287.CompactPole
