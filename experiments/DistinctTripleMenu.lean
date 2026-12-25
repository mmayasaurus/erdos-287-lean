import PrimitiveMenuPacking
set_option maxHeartbeats 0
/-! The seven proper subset sums of a three-site block include
0, three singleton sums and three pair sums. In odd characteristic
at most one singleton/pair collision is possible without a zero weight
or a zero pair. -/
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def tripleMenu (a b c : G) : Finset G := {0,a,b,c,a+b,a+c,b+c}
theorem triple_menu_lower_bound (a b c : G)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h1 : a+b≠0) (h2 : a+c≠0) (h3 : b+c≠0)
    (hodd : ∀ x : G,x+x=0 → x=0) :
    6≤(tripleMenu a b c).card := by
  have hpair1 : a+b≠a+c := by intro h; exact hbc (add_left_cancel h)
  have hpair2 : a+b≠b+c := by intro h; apply hac; exact add_right_cancel (by simpa only [add_comm b c] using h)
  have hpair3 : a+c≠b+c := by intro h; exact hab (add_right_cancel h)
  have h0a : (0:G)≠a := Ne.symm ha
  have h0b : (0:G)≠b := Ne.symm hb
  have h0c : (0:G)≠c := Ne.symm hc
  have h0p : (0:G)≠a+b := Ne.symm h1
  have h0q : (0:G)≠a+c := Ne.symm h2
  have h0r : (0:G)≠b+c := Ne.symm h3
  have hap : a≠a+b := by intro he; apply hb; exact add_left_cancel (show a+b=a+0 by simpa using he.symm)
  have haq : a≠a+c := by intro he; apply hc; exact add_left_cancel (show a+c=a+0 by simpa using he.symm)
  have hbp : b≠a+b := by intro he; apply ha; exact add_right_cancel (show a+b=0+b by simpa using he.symm)
  have hbr : b≠b+c := by intro he; apply hc; exact add_left_cancel (show b+c=b+0 by simpa using he.symm)
  have hcq : c≠a+c := by intro he; apply ha; exact add_right_cancel (show a+c=0+c by simpa using he.symm)
  have hcr : c≠b+c := by intro he; apply hb; exact add_right_cancel (show b+c=0+c by simpa using he.symm)
  have hAB : a=b+c → b=a+c → False := by
    intro ha' hb'
    have hz : c+c=0 := by
      rw [ha'] at hb'
      calc
        c+c = (b+c+c)-b := by abel
        _ = 0 := by rw [←hb']; simp
    exact hc (hodd _ hz)
  have hAC : a=b+c → c=a+b → False := by
    intro ha' hc'
    have hz : b+b=0 := by
      rw [ha'] at hc'
      calc
        b+b = (b+c+b)-c := by abel
        _ = 0 := by rw [←hc']; simp
    exact hb (hodd _ hz)
  have hBC : b=a+c → c=a+b → False := by
    intro hb' hc'
    have hz : a+a=0 := by
      rw [hb'] at hc'
      calc
        a+a = (a+(a+c))-c := by abel
        _ = 0 := by rw [←hc']; simp
    exact ha (hodd _ hz)
  by_cases hA : a=b+c
  · have hb' : b≠a+c := fun h=>hAB hA h
    have hc' : c≠a+b := fun h=>hAC hA h
    have hsub : ({0,a,b,c,a+b,a+c}:Finset G)⊆tripleMenu a b c := by intro x hx; simp only [tripleMenu,Finset.mem_insert,Finset.mem_singleton] at hx ⊢; tauto
    have hcard : ({0,a,b,c,a+b,a+c}:Finset G).card=6 := by simp [h0a,h0b,h0c,h0p,h0q,hab,hac,hbc,hap,haq,hbp,hb',hc',hcq,hpair1]
    exact hcard.ge.trans (Finset.card_le_card hsub)
  · by_cases hB : b=a+c
    · have hc' : c≠a+b := fun h=>hBC hB h
      have hsub : ({0,a,b,c,a+b,b+c}:Finset G)⊆tripleMenu a b c := by intro x hx; simp only [tripleMenu,Finset.mem_insert,Finset.mem_singleton] at hx ⊢; tauto
      have hcard : ({0,a,b,c,a+b,b+c}:Finset G).card=6 := by simp [h0a,h0b,h0c,h0p,h0r,hab,hac,hbc,hap,hA,hbp,hbr,hc',hcr,hpair2]
      exact hcard.ge.trans (Finset.card_le_card hsub)
    · have hsub : ({0,a,b,c,a+c,b+c}:Finset G)⊆tripleMenu a b c := by intro x hx; simp only [tripleMenu,Finset.mem_insert,Finset.mem_singleton] at hx ⊢; tauto
      have hcard : ({0,a,b,c,a+c,b+c}:Finset G).card=6 := by simp [h0a,h0b,h0c,h0q,h0r,hab,hac,hbc,haq,hA,hB,hbr,hcq,hcr,hpair3]
      exact hcard.ge.trans (Finset.card_le_card hsub)
#print axioms triple_menu_lower_bound
end
