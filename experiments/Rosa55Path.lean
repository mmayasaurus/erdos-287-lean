module
public import Rosa55Rows00
public import Rosa55Rows01
public import Rosa55Rows02
public import Rosa55Rows03
public import Rosa55Rows04
public import Rosa55Rows05
public import Rosa55Rows06
public import Rosa55Rows07
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
theorem rosa_55_row_conflict (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,56878≤d ∧ d≤157995)
    (hg : ∀ n, 58746≤n → n<157814 → n∈xs ∨ n+1∈xs) : False := by
  have pin58747 : 58747∈xs := by
    have homit : 58746∉xs := by
      intro hy
      apply rosa_row_0 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 58746 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin58965 : 58965∈xs := by
    have homit : 58964∉xs := by
      intro hy
      apply rosa_row_1 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 58964 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin59152 : 59152∈xs := by
    have homit : 59151∉xs := by
      intro hy
      apply rosa_row_2 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 59151 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin59216 : 59216∈xs := by
    have homit : 59217∉xs := by
      intro hy
      apply rosa_row_3 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 59216 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin59244 : 59244∈xs := by
    have homit : 59243∉xs := by
      intro hy
      apply rosa_row_4 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 59243 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin59626 : 59626∈xs := by
    have homit : 59627∉xs := by
      intro hy
      apply rosa_row_5 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 59626 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin60405 : 60405∈xs := by
    have homit : 60406∉xs := by
      intro hy
      apply rosa_row_6 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 60405 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin60998 : 60998∈xs := by
    have homit : 60999∉xs := by
      intro hy
      apply rosa_row_7 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 60998 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin62295 : 62295∈xs := by
    have homit : 62294∉xs := by
      intro hy
      apply rosa_row_8 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 62294 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin62387 : 62387∈xs := by
    have homit : 62386∉xs := by
      intro hy
      apply rosa_row_9 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 62386 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin62690 : 62690∈xs := by
    have homit : 62691∉xs := by
      intro hy
      apply rosa_row_10 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 62690 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin62734 : 62734∈xs := by
    have homit : 62735∉xs := by
      intro hy
      apply rosa_row_11 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 62734 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin62896 : 62896∈xs := by
    have homit : 62897∉xs := by
      intro hy
      apply rosa_row_12 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 62896 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin63522 : 63522∈xs := by
    have homit : 63521∉xs := by
      intro hy
      apply rosa_row_13 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 63521 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin63854 : 63854∈xs := by
    have homit : 63853∉xs := by
      intro hy
      apply rosa_row_14 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 63853 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin63885 : 63885∈xs := by
    have homit : 63884∉xs := by
      intro hy
      apply rosa_row_15 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 63884 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin64694 : 64694∈xs := by
    have homit : 64693∉xs := by
      intro hy
      apply rosa_row_16 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 64693 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin64810 : 64810∈xs := by
    have homit : 64811∉xs := by
      intro hy
      apply rosa_row_17 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 64810 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin66206 : 66206∈xs := by
    have homit : 66205∉xs := by
      intro hy
      apply rosa_row_18 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 66205 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin66228 : 66228∈xs := by
    have homit : 66227∉xs := by
      intro hy
      apply rosa_row_19 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 66227 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin66448 : 66448∈xs := by
    have homit : 66449∉xs := by
      intro hy
      apply rosa_row_20 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 66448 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin66546 : 66546∈xs := by
    have homit : 66545∉xs := by
      intro hy
      apply rosa_row_21 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 66545 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin66618 : 66618∈xs := by
    have homit : 66617∉xs := by
      intro hy
      apply rosa_row_22 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 66617 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin67051 : 67051∈xs := by
    have homit : 67052∉xs := by
      intro hy
      apply rosa_row_23 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 67051 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin67785 : 67785∈xs := by
    have homit : 67786∉xs := by
      intro hy
      apply rosa_row_24 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 67785 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin68627 : 68627∈xs := by
    have homit : 68626∉xs := by
      intro hy
      apply rosa_row_25 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 68626 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin68827 : 68827∈xs := by
    have homit : 68826∉xs := by
      intro hy
      apply rosa_row_26 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 68826 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin68981 : 68981∈xs := by
    have homit : 68982∉xs := by
      intro hy
      apply rosa_row_27 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 68981 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin69118 : 69118∈xs := by
    have homit : 69117∉xs := by
      intro hy
      apply rosa_row_28 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 69117 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin69260 : 69260∈xs := by
    have homit : 69259∉xs := by
      intro hy
      apply rosa_row_29 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 69259 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin69683 : 69683∈xs := by
    have homit : 69682∉xs := by
      intro hy
      apply rosa_row_30 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 69682 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin70319 : 70319∈xs := by
    have homit : 70318∉xs := by
      intro hy
      apply rosa_row_31 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 70318 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin70548 : 70548∈xs := by
    have homit : 70549∉xs := by
      intro hy
      apply rosa_row_32 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 70548 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin71666 : 71666∈xs := by
    have homit : 71667∉xs := by
      intro hy
      apply rosa_row_33 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 71666 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin71696 : 71696∈xs := by
    have homit : 71697∉xs := by
      intro hy
      apply rosa_row_34 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 71696 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin72054 : 72054∈xs := by
    have homit : 72053∉xs := by
      intro hy
      apply rosa_row_35 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 72053 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin72723 : 72723∈xs := by
    have homit : 72724∉xs := by
      intro hy
      apply rosa_row_36 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 72723 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin72976 : 72976∈xs := by
    have homit : 72977∉xs := by
      intro hy
      apply rosa_row_37 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 72976 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin73906 : 73906∈xs := by
    have homit : 73907∉xs := by
      intro hy
      apply rosa_row_38 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 73906 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin73940 : 73940∈xs := by
    have homit : 73939∉xs := by
      intro hy
      apply rosa_row_39 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 73939 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin74020 : 74020∈xs := by
    have homit : 74021∉xs := by
      intro hy
      apply rosa_row_40 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 74020 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin74069 : 74069∈xs := by
    have homit : 74068∉xs := by
      intro hy
      apply rosa_row_41 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 74068 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin74076 : 74076∈xs := by
    have homit : 74077∉xs := by
      intro hy
      apply rosa_row_42 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 74076 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin74532 : 74532∈xs := by
    have homit : 74531∉xs := by
      intro hy
      apply rosa_row_43 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 74531 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin74985 : 74985∈xs := by
    have homit : 74986∉xs := by
      intro hy
      apply rosa_row_44 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 74985 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin75413 : 75413∈xs := by
    have homit : 75414∉xs := by
      intro hy
      apply rosa_row_45 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 75413 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin76016 : 76016∈xs := by
    have homit : 76017∉xs := by
      intro hy
      apply rosa_row_46 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 76016 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin77266 : 77266∈xs := by
    have homit : 77267∉xs := by
      intro hy
      apply rosa_row_47 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 77266 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin78348 : 78348∈xs := by
    have homit : 78347∉xs := by
      intro hy
      apply rosa_row_48 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 78347 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin78426 : 78426∈xs := by
    have homit : 78427∉xs := by
      intro hy
      apply rosa_row_49 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 78426 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin78557 : 78557∈xs := by
    have homit : 78558∉xs := by
      intro hy
      apply rosa_row_50 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 78557 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin78907 : 78907∈xs := by
    have homit : 78906∉xs := by
      intro hy
      apply rosa_row_51 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 78906 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin79472 : 79472∈xs := by
    have homit : 79471∉xs := by
      intro hy
      apply rosa_row_52 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 79471 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin79562 : 79562∈xs := by
    have homit : 79561∉xs := by
      intro hy
      apply rosa_row_53 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 79561 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin79578 : 79578∈xs := by
    have homit : 79579∉xs := by
      intro hy
      apply rosa_row_54 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 79578 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin80060 : 80060∈xs := by
    have homit : 80059∉xs := by
      intro hy
      apply rosa_row_55 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 80059 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin80393 : 80393∈xs := by
    have homit : 80394∉xs := by
      intro hy
      apply rosa_row_56 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 80393 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin80658 : 80658∈xs := by
    have homit : 80657∉xs := by
      intro hy
      apply rosa_row_57 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 80657 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin80921 : 80921∈xs := by
    have homit : 80922∉xs := by
      intro hy
      apply rosa_row_58 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 80921 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin80985 : 80985∈xs := by
    have homit : 80986∉xs := by
      intro hy
      apply rosa_row_59 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 80985 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin81167 : 81167∈xs := by
    have homit : 81166∉xs := by
      intro hy
      apply rosa_row_60 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 81166 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin81334 : 81334∈xs := by
    have homit : 81335∉xs := by
      intro hy
      apply rosa_row_61 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 81334 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin81583 : 81583∈xs := by
    have homit : 81582∉xs := by
      intro hy
      apply rosa_row_62 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 81582 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin81904 : 81904∈xs := by
    have homit : 81905∉xs := by
      intro hy
      apply rosa_row_63 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 81904 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin81980 : 81980∈xs := by
    have homit : 81981∉xs := by
      intro hy
      apply rosa_row_64 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 81980 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin83060 : 83060∈xs := by
    have homit : 83059∉xs := by
      intro hy
      apply rosa_row_65 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 83059 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin83999 : 83999∈xs := by
    have homit : 83998∉xs := by
      intro hy
      apply rosa_row_66 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 83998 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin84567 : 84567∈xs := by
    have homit : 84566∉xs := by
      intro hy
      apply rosa_row_67 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 84566 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin84696 : 84696∈xs := by
    have homit : 84697∉xs := by
      intro hy
      apply rosa_row_68 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 84696 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin84983 : 84983∈xs := by
    have homit : 84982∉xs := by
      intro hy
      apply rosa_row_69 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 84982 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin85180 : 85180∈xs := by
    have homit : 85179∉xs := by
      intro hy
      apply rosa_row_70 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 85179 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin85518 : 85518∈xs := by
    have homit : 85517∉xs := by
      intro hy
      apply rosa_row_71 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 85517 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin86382 : 86382∈xs := by
    have homit : 86381∉xs := by
      intro hy
      apply rosa_row_72 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 86381 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin87213 : 87213∈xs := by
    have homit : 87212∉xs := by
      intro hy
      apply rosa_row_73 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 87212 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin87799 : 87799∈xs := by
    have homit : 87798∉xs := by
      intro hy
      apply rosa_row_74 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 87798 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin88420 : 88420∈xs := by
    have homit : 88419∉xs := by
      intro hy
      apply rosa_row_75 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 88419 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin88594 : 88594∈xs := by
    have homit : 88593∉xs := by
      intro hy
      apply rosa_row_76 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 88593 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin88728 : 88728∈xs := by
    have homit : 88729∉xs := by
      intro hy
      apply rosa_row_77 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 88728 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin88824 : 88824∈xs := by
    have homit : 88823∉xs := by
      intro hy
      apply rosa_row_78 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 88823 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin89085 : 89085∈xs := by
    have homit : 89084∉xs := by
      intro hy
      apply rosa_row_79 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 89084 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin89406 : 89406∈xs := by
    have homit : 89405∉xs := by
      intro hy
      apply rosa_row_80 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 89405 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin89743 : 89743∈xs := by
    have homit : 89742∉xs := by
      intro hy
      apply rosa_row_81 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 89742 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin90038 : 90038∈xs := by
    have homit : 90039∉xs := by
      intro hy
      apply rosa_row_82 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 90038 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin90178 : 90178∈xs := by
    have homit : 90177∉xs := by
      intro hy
      apply rosa_row_83 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 90177 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin90269 : 90269∈xs := by
    have homit : 90268∉xs := by
      intro hy
      apply rosa_row_84 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 90268 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin90380 : 90380∈xs := by
    have homit : 90379∉xs := by
      intro hy
      apply rosa_row_85 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 90379 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin90702 : 90702∈xs := by
    have homit : 90703∉xs := by
      intro hy
      apply rosa_row_86 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 90702 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin91062 : 91062∈xs := by
    have homit : 91063∉xs := by
      intro hy
      apply rosa_row_87 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 91062 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin91497 : 91497∈xs := by
    have homit : 91496∉xs := by
      intro hy
      apply rosa_row_88 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 91496 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin91754 : 91754∈xs := by
    have homit : 91753∉xs := by
      intro hy
      apply rosa_row_89 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 91753 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin91789 : 91789∈xs := by
    have homit : 91788∉xs := by
      intro hy
      apply rosa_row_90 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 91788 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin92069 : 92069∈xs := by
    have homit : 92068∉xs := by
      intro hy
      apply rosa_row_91 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 92068 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin92265 : 92265∈xs := by
    have homit : 92266∉xs := by
      intro hy
      apply rosa_row_92 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 92265 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin92646 : 92646∈xs := by
    have homit : 92647∉xs := by
      intro hy
      apply rosa_row_93 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 92646 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin93501 : 93501∈xs := by
    have homit : 93502∉xs := by
      intro hy
      apply rosa_row_94 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 93501 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin94101 : 94101∈xs := by
    have homit : 94102∉xs := by
      intro hy
      apply rosa_row_95 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 94101 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin94344 : 94344∈xs := by
    have homit : 94343∉xs := by
      intro hy
      apply rosa_row_96 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 94343 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin95022 : 95022∈xs := by
    have homit : 95021∉xs := by
      intro hy
      apply rosa_row_97 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 95021 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin96648 : 96648∈xs := by
    have homit : 96649∉xs := by
      intro hy
      apply rosa_row_98 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 96648 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin96752 : 96752∈xs := by
    have homit : 96753∉xs := by
      intro hy
      apply rosa_row_99 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 96752 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin96858 : 96858∈xs := by
    have homit : 96857∉xs := by
      intro hy
      apply rosa_row_100 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 96857 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin97182 : 97182∈xs := by
    have homit : 97181∉xs := by
      intro hy
      apply rosa_row_101 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 97181 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin97597 : 97597∈xs := by
    have homit : 97598∉xs := by
      intro hy
      apply rosa_row_102 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 97597 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin98582 : 98582∈xs := by
    have homit : 98581∉xs := by
      intro hy
      apply rosa_row_103 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 98581 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin98812 : 98812∈xs := by
    have homit : 98811∉xs := by
      intro hy
      apply rosa_row_104 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 98811 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin99340 : 99340∈xs := by
    have homit : 99339∉xs := by
      intro hy
      apply rosa_row_105 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 99339 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin99943 : 99943∈xs := by
    have homit : 99942∉xs := by
      intro hy
      apply rosa_row_106 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 99942 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin100208 : 100208∈xs := by
    have homit : 100207∉xs := by
      intro hy
      apply rosa_row_107 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 100207 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin100342 : 100342∈xs := by
    have homit : 100341∉xs := by
      intro hy
      apply rosa_row_108 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 100341 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin100427 : 100427∈xs := by
    have homit : 100428∉xs := by
      intro hy
      apply rosa_row_109 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 100427 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin100675 : 100675∈xs := by
    have homit : 100676∉xs := by
      intro hy
      apply rosa_row_110 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 100675 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin101662 : 101662∈xs := by
    have homit : 101663∉xs := by
      intro hy
      apply rosa_row_111 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 101662 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin102206 : 102206∈xs := by
    have homit : 102205∉xs := by
      intro hy
      apply rosa_row_112 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 102205 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin102380 : 102380∈xs := by
    have homit : 102381∉xs := by
      intro hy
      apply rosa_row_113 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 102380 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin102940 : 102940∈xs := by
    have homit : 102939∉xs := by
      intro hy
      apply rosa_row_114 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 102939 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin103338 : 103338∈xs := by
    have homit : 103337∉xs := by
      intro hy
      apply rosa_row_115 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 103337 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin104078 : 104078∈xs := by
    have homit : 104079∉xs := by
      intro hy
      apply rosa_row_116 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 104078 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin104307 : 104307∈xs := by
    have homit : 104306∉xs := by
      intro hy
      apply rosa_row_117 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 104306 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin104702 : 104702∈xs := by
    have homit : 104701∉xs := by
      intro hy
      apply rosa_row_118 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 104701 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin105578 : 105578∈xs := by
    have homit : 105579∉xs := by
      intro hy
      apply rosa_row_119 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 105578 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin106104 : 106104∈xs := by
    have homit : 106103∉xs := by
      intro hy
      apply rosa_row_120 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 106103 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin106137 : 106137∈xs := by
    have homit : 106136∉xs := by
      intro hy
      apply rosa_row_121 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 106136 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin106902 : 106902∈xs := by
    have homit : 106903∉xs := by
      intro hy
      apply rosa_row_122 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 106902 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin107711 : 107711∈xs := by
    have homit : 107710∉xs := by
      intro hy
      apply rosa_row_123 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 107710 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin107980 : 107980∈xs := by
    have homit : 107979∉xs := by
      intro hy
      apply rosa_row_124 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 107979 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin108729 : 108729∈xs := by
    have homit : 108728∉xs := by
      intro hy
      apply rosa_row_125 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 108728 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin109399 : 109399∈xs := by
    have homit : 109398∉xs := by
      intro hy
      apply rosa_row_126 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 109398 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin109464 : 109464∈xs := by
    have homit : 109465∉xs := by
      intro hy
      apply rosa_row_127 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 109464 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin109638 : 109638∈xs := by
    have homit : 109637∉xs := by
      intro hy
      apply rosa_row_128 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 109637 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin109660 : 109660∈xs := by
    have homit : 109661∉xs := by
      intro hy
      apply rosa_row_129 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 109660 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin110068 : 110068∈xs := by
    have homit : 110069∉xs := by
      intro hy
      apply rosa_row_130 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 110068 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin110219 : 110219∈xs := by
    have homit : 110218∉xs := by
      intro hy
      apply rosa_row_131 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 110218 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin110525 : 110525∈xs := by
    have homit : 110524∉xs := by
      intro hy
      apply rosa_row_132 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 110524 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin110673 : 110673∈xs := by
    have homit : 110674∉xs := by
      intro hy
      apply rosa_row_133 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 110673 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin110910 : 110910∈xs := by
    have homit : 110909∉xs := by
      intro hy
      apply rosa_row_134 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 110909 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin111030 : 111030∈xs := by
    have homit : 111029∉xs := by
      intro hy
      apply rosa_row_135 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 111029 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin112025 : 112025∈xs := by
    have homit : 112026∉xs := by
      intro hy
      apply rosa_row_136 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 112025 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin112131 : 112131∈xs := by
    have homit : 112130∉xs := by
      intro hy
      apply rosa_row_137 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 112130 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin112756 : 112756∈xs := by
    have homit : 112757∉xs := by
      intro hy
      apply rosa_row_138 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 112756 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin112878 : 112878∈xs := by
    have homit : 112877∉xs := by
      intro hy
      apply rosa_row_139 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 112877 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin113001 : 113001∈xs := by
    have homit : 113002∉xs := by
      intro hy
      apply rosa_row_140 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 113001 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin113999 : 113999∈xs := by
    have homit : 113998∉xs := by
      intro hy
      apply rosa_row_141 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 113998 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin114223 : 114223∈xs := by
    have homit : 114222∉xs := by
      intro hy
      apply rosa_row_142 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 114222 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin114279 : 114279∈xs := by
    have homit : 114278∉xs := by
      intro hy
      apply rosa_row_143 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 114278 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin114772 : 114772∈xs := by
    have homit : 114773∉xs := by
      intro hy
      apply rosa_row_144 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 114772 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin114946 : 114946∈xs := by
    have homit : 114947∉xs := by
      intro hy
      apply rosa_row_145 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 114946 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin114993 : 114993∈xs := by
    have homit : 114992∉xs := by
      intro hy
      apply rosa_row_146 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 114992 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin115224 : 115224∈xs := by
    have homit : 115223∉xs := by
      intro hy
      apply rosa_row_147 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 115223 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin115944 : 115944∈xs := by
    have homit : 115945∉xs := by
      intro hy
      apply rosa_row_148 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 115944 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin116087 : 116087∈xs := by
    have homit : 116086∉xs := by
      intro hy
      apply rosa_row_149 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 116086 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin116506 : 116506∈xs := by
    have homit : 116507∉xs := by
      intro hy
      apply rosa_row_150 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 116506 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin116527 : 116527∈xs := by
    have homit : 116526∉xs := by
      intro hy
      apply rosa_row_151 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 116526 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin116658 : 116658∈xs := by
    have homit : 116657∉xs := by
      intro hy
      apply rosa_row_152 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 116657 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin116823 : 116823∈xs := by
    have homit : 116822∉xs := by
      intro hy
      apply rosa_row_153 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 116822 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin117737 : 117737∈xs := by
    have homit : 117736∉xs := by
      intro hy
      apply rosa_row_154 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 117736 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin118225 : 118225∈xs := by
    have homit : 118226∉xs := by
      intro hy
      apply rosa_row_155 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 118225 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin118432 : 118432∈xs := by
    have homit : 118431∉xs := by
      intro hy
      apply rosa_row_156 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 118431 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin118488 : 118488∈xs := by
    have homit : 118489∉xs := by
      intro hy
      apply rosa_row_157 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 118488 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin118775 : 118775∈xs := by
    have homit : 118774∉xs := by
      intro hy
      apply rosa_row_158 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 118774 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin118871 : 118871∈xs := by
    have homit : 118870∉xs := by
      intro hy
      apply rosa_row_159 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 118870 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin119343 : 119343∈xs := by
    have homit : 119342∉xs := by
      intro hy
      apply rosa_row_160 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 119342 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin120090 : 120090∈xs := by
    have homit : 120091∉xs := by
      intro hy
      apply rosa_row_161 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 120090 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin120146 : 120146∈xs := by
    have homit : 120145∉xs := by
      intro hy
      apply rosa_row_162 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 120145 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin120437 : 120437∈xs := by
    have homit : 120436∉xs := by
      intro hy
      apply rosa_row_163 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 120436 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin120936 : 120936∈xs := by
    have homit : 120937∉xs := by
      intro hy
      apply rosa_row_164 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 120936 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin120987 : 120987∈xs := by
    have homit : 120986∉xs := by
      intro hy
      apply rosa_row_165 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 120986 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin121205 : 121205∈xs := by
    have homit : 121206∉xs := by
      intro hy
      apply rosa_row_166 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 121205 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin121996 : 121996∈xs := by
    have homit : 121997∉xs := by
      intro hy
      apply rosa_row_167 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 121996 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin122001 : 122001∈xs := by
    have homit : 122002∉xs := by
      intro hy
      apply rosa_row_168 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 122001 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin122013 : 122013∈xs := by
    have homit : 122014∉xs := by
      intro hy
      apply rosa_row_169 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 122013 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin122386 : 122386∈xs := by
    have homit : 122387∉xs := by
      intro hy
      apply rosa_row_170 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 122386 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin122970 : 122970∈xs := by
    have homit : 122971∉xs := by
      intro hy
      apply rosa_row_171 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 122970 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin123511 : 123511∈xs := by
    have homit : 123512∉xs := by
      intro hy
      apply rosa_row_172 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 123511 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin123515 : 123515∈xs := by
    have homit : 123514∉xs := by
      intro hy
      apply rosa_row_173 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 123514 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin123526 : 123526∈xs := by
    have homit : 123527∉xs := by
      intro hy
      apply rosa_row_174 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 123526 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin123763 : 123763∈xs := by
    have homit : 123762∉xs := by
      intro hy
      apply rosa_row_175 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 123762 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin123788 : 123788∈xs := by
    have homit : 123787∉xs := by
      intro hy
      apply rosa_row_176 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 123787 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin124093 : 124093∈xs := by
    have homit : 124094∉xs := by
      intro hy
      apply rosa_row_177 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 124093 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin124668 : 124668∈xs := by
    have homit : 124669∉xs := by
      intro hy
      apply rosa_row_178 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 124668 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin124826 : 124826∈xs := by
    have homit : 124827∉xs := by
      intro hy
      apply rosa_row_179 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 124826 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin125975 : 125975∈xs := by
    have homit : 125974∉xs := by
      intro hy
      apply rosa_row_180 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 125974 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin126302 : 126302∈xs := by
    have homit : 126301∉xs := by
      intro hy
      apply rosa_row_181 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 126301 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin126353 : 126353∈xs := by
    have homit : 126354∉xs := by
      intro hy
      apply rosa_row_182 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 126353 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin126937 : 126937∈xs := by
    have homit : 126938∉xs := by
      intro hy
      apply rosa_row_183 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 126937 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin126987 : 126987∈xs := by
    have homit : 126986∉xs := by
      intro hy
      apply rosa_row_184 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 126986 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin127044 : 127044∈xs := by
    have homit : 127045∉xs := by
      intro hy
      apply rosa_row_185 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 127044 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin127069 : 127069∈xs := by
    have homit : 127068∉xs := by
      intro hy
      apply rosa_row_186 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 127068 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin127708 : 127708∈xs := by
    have homit : 127707∉xs := by
      intro hy
      apply rosa_row_187 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 127707 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin127770 : 127770∈xs := by
    have homit : 127771∉xs := by
      intro hy
      apply rosa_row_188 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 127770 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin128277 : 128277∈xs := by
    have homit : 128276∉xs := by
      intro hy
      apply rosa_row_189 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 128276 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin129535 : 129535∈xs := by
    have homit : 129534∉xs := by
      intro hy
      apply rosa_row_190 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 129534 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin129620 : 129620∈xs := by
    have homit : 129619∉xs := by
      intro hy
      apply rosa_row_191 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 129619 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin130437 : 130437∈xs := by
    have homit : 130436∉xs := by
      intro hy
      apply rosa_row_192 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 130436 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin130573 : 130573∈xs := by
    have homit : 130574∉xs := by
      intro hy
      apply rosa_row_193 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 130573 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin131014 : 131014∈xs := by
    have homit : 131013∉xs := by
      intro hy
      apply rosa_row_194 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 131013 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin131523 : 131523∈xs := by
    have homit : 131522∉xs := by
      intro hy
      apply rosa_row_195 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 131522 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin132630 : 132630∈xs := by
    have homit : 132629∉xs := by
      intro hy
      apply rosa_row_196 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 132629 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin132891 : 132891∈xs := by
    have homit : 132892∉xs := by
      intro hy
      apply rosa_row_197 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 132891 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin133092 : 133092∈xs := by
    have homit : 133091∉xs := by
      intro hy
      apply rosa_row_198 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 133091 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin133236 : 133236∈xs := by
    have homit : 133235∉xs := by
      intro hy
      apply rosa_row_199 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 133235 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin133654 : 133654∈xs := by
    have homit : 133655∉xs := by
      intro hy
      apply rosa_row_200 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 133654 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin133822 : 133822∈xs := by
    have homit : 133821∉xs := by
      intro hy
      apply rosa_row_201 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 133821 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin134102 : 134102∈xs := by
    have homit : 134103∉xs := by
      intro hy
      apply rosa_row_202 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 134102 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin134428 : 134428∈xs := by
    have homit : 134427∉xs := by
      intro hy
      apply rosa_row_203 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 134427 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin135067 : 135067∈xs := by
    have homit : 135066∉xs := by
      intro hy
      apply rosa_row_204 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 135066 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin135570 : 135570∈xs := by
    have homit : 135571∉xs := by
      intro hy
      apply rosa_row_205 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 135570 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin136392 : 136392∈xs := by
    have homit : 136393∉xs := by
      intro hy
      apply rosa_row_206 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 136392 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin136593 : 136593∈xs := by
    have homit : 136592∉xs := by
      intro hy
      apply rosa_row_207 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 136592 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin136789 : 136789∈xs := by
    have homit : 136788∉xs := by
      intro hy
      apply rosa_row_208 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 136788 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin136937 : 136937∈xs := by
    have homit : 136936∉xs := by
      intro hy
      apply rosa_row_209 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 136936 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin137585 : 137585∈xs := by
    have homit : 137584∉xs := by
      intro hy
      apply rosa_row_210 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 137584 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin138236 : 138236∈xs := by
    have homit : 138235∉xs := by
      intro hy
      apply rosa_row_211 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 138235 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin138520 : 138520∈xs := by
    have homit : 138519∉xs := by
      intro hy
      apply rosa_row_212 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 138519 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin138630 : 138630∈xs := by
    have homit : 138629∉xs := by
      intro hy
      apply rosa_row_213 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 138629 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin139229 : 139229∈xs := by
    have homit : 139228∉xs := by
      intro hy
      apply rosa_row_214 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 139228 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin140089 : 140089∈xs := by
    have homit : 140090∉xs := by
      intro hy
      apply rosa_row_215 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 140089 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin140486 : 140486∈xs := by
    have homit : 140485∉xs := by
      intro hy
      apply rosa_row_216 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 140485 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin140638 : 140638∈xs := by
    have homit : 140639∉xs := by
      intro hy
      apply rosa_row_217 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 140638 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin141160 : 141160∈xs := by
    have homit : 141161∉xs := by
      intro hy
      apply rosa_row_218 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 141160 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin141652 : 141652∈xs := by
    have homit : 141651∉xs := by
      intro hy
      apply rosa_row_219 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 141651 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin141870 : 141870∈xs := by
    have homit : 141871∉xs := by
      intro hy
      apply rosa_row_220 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 141870 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin141983 : 141983∈xs := by
    have homit : 141982∉xs := by
      intro hy
      apply rosa_row_221 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 141982 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin142558 : 142558∈xs := by
    have homit : 142559∉xs := by
      intro hy
      apply rosa_row_222 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 142558 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin144030 : 144030∈xs := by
    have homit : 144031∉xs := by
      intro hy
      apply rosa_row_223 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 144030 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin144183 : 144183∈xs := by
    have homit : 144182∉xs := by
      intro hy
      apply rosa_row_224 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 144182 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin144794 : 144794∈xs := by
    have homit : 144793∉xs := by
      intro hy
      apply rosa_row_225 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 144793 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin144806 : 144806∈xs := by
    have homit : 144805∉xs := by
      intro hy
      apply rosa_row_226 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 144805 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin145287 : 145287∈xs := by
    have homit : 145286∉xs := by
      intro hy
      apply rosa_row_227 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 145286 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin145952 : 145952∈xs := by
    have homit : 145953∉xs := by
      intro hy
      apply rosa_row_228 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 145952 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin147564 : 147564∈xs := by
    have homit : 147563∉xs := by
      intro hy
      apply rosa_row_229 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 147563 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin148138 : 148138∈xs := by
    have homit : 148139∉xs := by
      intro hy
      apply rosa_row_230 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 148138 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin148909 : 148909∈xs := by
    have homit : 148908∉xs := by
      intro hy
      apply rosa_row_231 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 148908 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin149263 : 149263∈xs := by
    have homit : 149262∉xs := by
      intro hy
      apply rosa_row_232 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 149262 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin149970 : 149970∈xs := by
    have homit : 149969∉xs := by
      intro hy
      apply rosa_row_233 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 149969 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin150502 : 150502∈xs := by
    have homit : 150503∉xs := by
      intro hy
      apply rosa_row_234 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 150502 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin151170 : 151170∈xs := by
    have homit : 151169∉xs := by
      intro hy
      apply rosa_row_235 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 151169 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin151577 : 151577∈xs := by
    have homit : 151576∉xs := by
      intro hy
      apply rosa_row_236 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 151576 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin151770 : 151770∈xs := by
    have homit : 151769∉xs := by
      intro hy
      apply rosa_row_237 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 151769 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin152114 : 152114∈xs := by
    have homit : 152113∉xs := by
      intro hy
      apply rosa_row_238 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 152113 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin152372 : 152372∈xs := by
    have homit : 152371∉xs := by
      intro hy
      apply rosa_row_239 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 152371 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin153309 : 153309∈xs := by
    have homit : 153308∉xs := by
      intro hy
      apply rosa_row_240 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 153308 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin153524 : 153524∈xs := by
    have homit : 153523∉xs := by
      intro hy
      apply rosa_row_241 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 153523 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin153568 : 153568∈xs := by
    have homit : 153569∉xs := by
      intro hy
      apply rosa_row_242 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 153568 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin153646 : 153646∈xs := by
    have homit : 153645∉xs := by
      intro hy
      apply rosa_row_243 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 153645 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin153661 : 153661∈xs := by
    have homit : 153662∉xs := by
      intro hy
      apply rosa_row_244 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 153661 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin154592 : 154592∈xs := by
    have homit : 154591∉xs := by
      intro hy
      apply rosa_row_245 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 154591 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin154969 : 154969∈xs := by
    have homit : 154970∉xs := by
      intro hy
      apply rosa_row_246 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 154969 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin155442 : 155442∈xs := by
    have homit : 155443∉xs := by
      intro hy
      apply rosa_row_247 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 155442 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin155835 : 155835∈xs := by
    have homit : 155834∉xs := by
      intro hy
      apply rosa_row_248 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 155834 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin155932 : 155932∈xs := by
    have homit : 155931∉xs := by
      intro hy
      apply rosa_row_249 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 155931 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin156057 : 156057∈xs := by
    have homit : 156056∉xs := by
      intro hy
      apply rosa_row_250 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 156056 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin156117 : 156117∈xs := by
    have homit : 156118∉xs := by
      intro hy
      apply rosa_row_251 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 156117 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin156627 : 156627∈xs := by
    have homit : 156628∉xs := by
      intro hy
      apply rosa_row_252 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 156627 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin156725 : 156725∈xs := by
    have homit : 156724∉xs := by
      intro hy
      apply rosa_row_253 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 156724 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin156829 : 156829∈xs := by
    have homit : 156830∉xs := by
      intro hy
      apply rosa_row_254 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 156829 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin157222 : 157222∈xs := by
    have homit : 157223∉xs := by
      intro hy
      apply rosa_row_255 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 157222 (by decide) (by decide)
    exact gap.resolve_right homit
  have pin157240 : 157240∈xs := by
    have homit : 157239∉xs := by
      intro hy
      apply rosa_row_256 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 157239 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin157583 : 157583∈xs := by
    have homit : 157582∉xs := by
      intro hy
      apply rosa_row_257 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 157582 (by decide) (by decide)
    exact gap.resolve_left homit
  have pin157814 : 157814∈xs := by
    have homit : 157813∉xs := by
      intro hy
      apply rosa_row_258 xs hpos he ho hb
      intro c hc; simp at hc; subst c; exact hy
    have gap := hg 157813 (by decide) (by decide)
    exact gap.resolve_left homit
  have conflict3463 : 65797∈xs → 145446∈xs → False := by
    intro ha hb'
    apply rosa_row_259 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin69260
    · exact pin72723
    · exact pin90038
    · exact pin93501
    · exact pin100427
    · exact pin114279
    · exact pin121205
    · exact pin124668
    · exact pin138520
    · exact pin141983
    · exact hb'
    · exact pin148909
    · exact pin152372
    · exact pin155835
  have conflict3529 : 77638∈xs → 155276∈xs → False := by
    intro ha hb'
    apply rosa_row_260 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin63522
    · exact pin67051
    · exact ha
    · exact pin81167
    · exact pin84696
    · exact pin91754
    · exact pin98812
    · exact pin109399
    · exact pin123515
    · exact pin127044
    · exact pin130573
    · exact pin134102
    · exact pin141160
    · exact hb'
  have conflict3697 : 77637∈xs → 155274∈xs → False := by
    intro ha hb'
    apply rosa_row_261 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin59152
    · exact pin66546
    · exact pin73940
    · exact ha
    · exact pin81334
    · exact pin88728
    · exact pin110910
    · exact pin122001
    · exact pin133092
    · exact pin136789
    · exact pin140486
    · exact pin144183
    · exact pin151577
    · exact hb'
  have conflict3701 : 85123∈xs → 148040∈xs → False := by
    intro ha hb'
    apply rosa_row_262 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin59216
    · exact pin66618
    · exact pin70319
    · exact pin74020
    · exact ha
    · exact pin88824
    · exact pin111030
    · exact pin118432
    · exact pin129535
    · exact pin133236
    · exact pin136937
    · exact pin140638
    · exact hb'
    · exact pin155442
  have conflict3931 : 66827∈xs → 145447∈xs → False := by
    intro ha hb'
    apply rosa_row_263 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin58965
    · exact pin62896
    · exact ha
    · exact pin94344
    · exact pin102206
    · exact pin106137
    · exact pin110068
    · exact pin113999
    · exact pin133654
    · exact pin137585
    · exact hb'
    · exact pin153309
    · exact pin157240
  have conflict4003 : 136102∈xs → 148111∈xs → False := by
    intro ha hb'
    apply rosa_row_264 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin72054
    · exact pin80060
    · exact pin92069
    · exact pin104078
    · exact pin116087
    · exact pin120090
    · exact pin124093
    · exact ha
    · exact hb'
    · exact pin152114
    · exact pin156117
  have conflict4027 : 144972∈xs → 153026∈xs → False := by
    intro ha hb'
    apply rosa_row_265 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin60405
    · exact pin84567
    · exact pin88594
    · exact pin96648
    · exact pin100675
    · exact pin104702
    · exact pin108729
    · exact pin112756
    · exact pin132891
    · exact ha
    · exact hb'
  have conflict4099 : 77881∈xs → 106574∈xs → False := by
    intro ha hb'
    apply rosa_row_266 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin69683
    · exact ha
    · exact pin81980
    · exact pin90178
    · exact hb'
    · exact pin110673
    · exact pin114772
    · exact pin118871
    · exact pin122970
    · exact pin127069
    · exact pin147564
  have conflict4153 : 91366∈xs → 107978∈xs → False := by
    intro ha hb'
    apply rosa_row_267 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin62295
    · exact pin66448
    · exact pin78907
    · exact pin83060
    · exact pin87213
    · exact ha
    · exact hb'
    · exact pin112131
    · exact pin120437
    · exact pin153661
    · exact pin157814
  have conflict4259 : 149065∈xs → 153324∈xs → False := by
    intro ha hb'
    apply rosa_row_268 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin59626
    · exact pin63885
    · exact pin80921
    · exact pin85180
    · exact pin114993
    · exact pin123511
    · exact pin127770
    · exact pin144806
    · exact ha
    · exact hb'
    · exact pin157583
  have conflict4357 : 104568∈xs → 130710∈xs → False := by
    intro ha hb'
    apply rosa_row_269 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin60998
    · exact pin74069
    · exact pin78426
    · exact pin91497
    · exact ha
    · exact pin121996
    · exact pin126353
    · exact hb'
    · exact pin135067
    · exact pin148138
  have conflict4421 : 75157∈xs → 97262∈xs → False := by
    intro ha hb'
    apply rosa_row_270 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin79578
    · exact pin83999
    · exact pin88420
    · exact hb'
    · exact pin106104
    · exact pin110525
    · exact pin114946
    · exact pin123788
    · exact pin132630
  have conflict4481 : 67215∈xs → 147873∈xs → False := by
    intro ha hb'
    apply rosa_row_271 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin62734
    · exact ha
    · exact pin71696
    · exact pin80658
    · exact pin94101
    · exact pin98582
    · exact pin112025
    · exact pin116506
    · exact pin120987
    · exact hb'
  have conflict4519 : 81342∈xs → 85861∈xs → False := by
    intro ha hb'
    apply rosa_row_272 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin58747
    · exact pin67785
    · exact ha
    · exact hb'
    · exact pin90380
    · exact pin122013
    · exact pin135570
    · exact pin140089
    · exact pin153646
  have conflict4561 : 91220∈xs → 114025∈xs → False := by
    intro ha hb'
    apply rosa_row_273 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin63854
    · exact pin72976
    · exact ha
    · exact pin100342
    · exact pin109464
    · exact hb'
    · exact pin127708
    · exact pin145952
  have conflict4621 : 106283∈xs → 147872∈xs → False := by
    intro ha hb'
    apply rosa_row_274 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin64694
    · exact pin78557
    · exact pin87799
    · exact pin101662
    · exact ha
    · exact pin120146
    · exact pin138630
    · exact hb'
  have conflict4729 : 85122∈xs → 137141∈xs → False := by
    intro ha hb'
    apply rosa_row_275 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin66206
    · exact pin80393
    · exact ha
    · exact pin118225
    · exact hb'
    · exact pin141870
    · exact pin156057
  have conflict4751 : 61763∈xs → 114024∈xs → False := by
    intro ha hb'
    apply rosa_row_276 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin76016
    · exact pin85518
    · exact pin90269
    · exact hb'
    · exact pin118775
    · exact pin123526
    · exact pin128277
  have conflict4799 : 76784∈xs → 119975∈xs → False := by
    intro ha hb'
    apply rosa_row_277 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin62387
    · exact ha
    · exact pin81583
    · exact pin86382
    · exact pin105578
    · exact hb'
    · exact pin153568
  have conflict4801 : 67214∈xs → 91219∈xs → False := by
    intro ha hb'
    apply rosa_row_278 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin115224
    · exact pin124826
    · exact pin134428
    · exact pin139229
    · exact pin144030
  have conflict4831 : 106282∈xs → 111113∈xs → False := by
    intro ha hb'
    apply rosa_row_279 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin91789
    · exact ha
    · exact hb'
    · exact pin115944
    · exact pin130437
    · exact pin154592
  have conflict4937 : 123425∈xs → 148110∈xs → False := by
    intro ha hb'
    apply rosa_row_280 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin59244
    · exact pin69118
    · exact pin118488
    · exact ha
    · exact pin138236
    · exact hb'
  have conflict4967 : 64571∈xs → 139076∈xs → False := by
    intro ha hb'
    apply rosa_row_281 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin79472
    · exact pin89406
    · exact pin99340
    · exact pin104307
    · exact hb'
  have conflict4999 : 119976∈xs → 144971∈xs → False := by
    intro ha hb'
    apply rosa_row_282 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin74985
    · exact pin84983
    · exact ha
    · exact hb'
    · exact pin149970
    · exact pin154969
  have conflict5039 : 75585∈xs → 110858∈xs → False := by
    intro ha hb'
    apply rosa_row_283 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin90702
    · exact hb'
    · exact pin120936
    · exact pin125975
    · exact pin131014
    · exact pin151170
  have conflict5059 : 60708∈xs → 121416∈xs → False := by
    intro ha hb'
    apply rosa_row_284 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin91062
    · exact hb'
    · exact pin136593
    · exact pin141652
    · exact pin151770
    · exact pin156829
  have conflict5119 : 76785∈xs → 97261∈xs → False := by
    intro ha hb'
    apply rosa_row_285 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin71666
    · exact ha
    · exact pin81904
    · exact hb'
    · exact pin102380
    · exact pin117737
  have conflict5147 : 61764∈xs → 118381∈xs → False := by
    intro ha hb'
    apply rosa_row_286 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin92646
    · exact pin102940
    · exact hb'
    · exact pin133822
    · exact pin149263
  have conflict5279 : 110859∈xs → 121417∈xs → False := by
    intro ha hb'
    apply rosa_row_287 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pin68627
    · exact pin73906
    · exact pin89743
    · exact pin95022
    · exact ha
    · exact hb'
  have conflict5381 : 64572∈xs → 118382∈xs → False := by
    intro ha hb'
    apply rosa_row_288 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin96858
    · exact pin113001
    · exact hb'
    · exact pin123763
    · exact pin145287
  have conflict5399 : 59389∈xs → 75586∈xs → False := by
    intro ha hb'
    apply rosa_row_289 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin80985
    · exact pin97182
    · exact pin107980
  have conflict5483 : 65796∈xs → 148041∈xs → False := by
    intro ha hb'
    apply rosa_row_290 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin109660
    · exact pin142558
    · exact hb'
    · exact pin153524
  have conflict5519 : 60709∈xs → 121418∈xs → False := by
    intro ha hb'
    apply rosa_row_291 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact pin66228
    · exact pin77266
    · exact hb'
    · exact pin126937
  have conflict5563 : 77882∈xs → 139075∈xs → False := by
    intro ha hb'
    apply rosa_row_292 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ha
    · exact pin116823
    · exact pin122386
    · exact hb'
  have conflict5569 : 66828∈xs → 139225∈xs → False := by
    intro ha hb'
    apply rosa_row_293 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin144794
    · exact pin155932
  have conflict5669 : 90704∈xs → 124718∈xs → False := by
    intro ha hb'
    apply rosa_row_294 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact ha
    · exact pin107711
    · exact hb'
  have conflict5683 : 107977∈xs → 130709∈xs → False := by
    intro ha hb'
    apply rosa_row_295 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact pin79562
    · exact ha
    · exact pin119343
    · exact hb'
    · exact pin136392
  have conflict5741 : 68892∈xs → 86115∈xs → False := by
    intro ha hb'
    apply rosa_row_296 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin97597
    · exact pin103338
    · exact pin126302
  have conflict5801 : 121821∈xs → 139224∈xs → False := by
    intro ha hb'
    apply rosa_row_297 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact pin75413
    · exact pin110219
    · exact ha
    · exact hb'
    · exact pin156627
  have conflict5879 : 94064∈xs → 123459∈xs → False := by
    intro ha hb'
    apply rosa_row_298 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact pin70548
    · exact ha
    · exact pin99943
    · exact hb'
  have conflict5939 : 59390∈xs → 124719∈xs → False := by
    intro ha hb'
    apply rosa_row_299 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ha
    · exact pin89085
    · exact pin106902
    · exact hb'
  have conflict6047 : 60470∈xs → 90705∈xs → False := by
    intro ha hb'
    apply rosa_row_300 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin96752
    · exact pin126987
    · exact pin157222
  have conflict6091 : 91365∈xs → 121820∈xs → False := by
    intro ha hb'
    apply rosa_row_301 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact ha
    · exact pin109638
    · exact hb'
  have conflict6121 : 97936∈xs → 153025∈xs → False := by
    intro ha hb'
    apply rosa_row_302 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb'
  have conflict6133 : 85862∈xs → 153325∈xs → False := by
    intro ha hb'
    apply rosa_row_303 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact ha
    · exact pin116527
    · exact hb'
  have conflict6151 : 86114∈xs → 104567∈xs → False := by
    intro ha hb'
    apply rosa_row_304 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact ha
    · exact pin92265
    · exact hb'
  have conflict6173 : 111114∈xs → 123460∈xs → False := by
    intro ha hb'
    apply rosa_row_305 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact pin74076
    · exact ha
    · exact hb'
  have conflict6211 : 149064∈xs → 155275∈xs → False := by
    intro ha hb'
    apply rosa_row_306 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact pin74532
    · exact ha
    · exact hb'
  have conflict6257 : 81341∈xs → 150168∈xs → False := by
    intro ha hb'
    apply rosa_row_307 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact pin68827
    · exact ha
    · exact hb'
  have conflict6263 : 68893∈xs → 75156∈xs → False := by
    intro ha hb'
    apply rosa_row_308 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin100208
    · exact pin131523
  have conflict6269 : 106573∈xs → 125380∈xs → False := by
    intro ha hb'
    apply rosa_row_309 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact pin62690
    · exact ha
    · exact hb'
    · exact pin156725
  have conflict6271 : 75252∈xs → 94065∈xs → False := by
    intro ha hb'
    apply rosa_row_310 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact pin68981
    · exact ha
    · exact hb'
    · exact pin112878
  have conflict6299 : 100784∈xs → 138578∈xs → False := by
    intro ha hb'
    apply rosa_row_311 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb'
  have conflict6481 : 123139∈xs → 136101∈xs → False := by
    intro ha hb'
    apply rosa_row_312 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact pin64810
    · exact pin116658
    · exact ha
    · exact pin129620
    · exact hb'
  have conflict6529 : 97935∈xs → 150167∈xs → False := by
    intro ha hb'
    apply rosa_row_313 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact pin78348
    · exact ha
    · exact hb'
  have conflict6599 : 125381∈xs → 138579∈xs → False := by
    intro ha hb'
    apply rosa_row_314 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb'
  have conflict6719 : 60471∈xs → 100785∈xs → False := by
    intro ha hb'
    apply rosa_row_315 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin114223
  have conflict6841 : 75251∈xs → 123138∈xs → False := by
    intro ha hb'
    apply rosa_row_316 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl | rfl
    · exact ha
    · exact hb'
    · exact pin150502
  have conflict6857 : 123426∈xs → 137140∈xs → False := by
    intro ha hb'
    apply rosa_row_317 xs hpos he ho hb
    intro c hc; simp at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb'
  have force155275 : 155275∈xs := by
    apply Classical.byContradiction
    intro hx
    have ga := hg 155274 (by decide) (by decide)
    have gb := hg 155275 (by decide) (by decide)
    have ha : 155274∈xs := ga.resolve_right hx
    have hb : 155276∈xs := gb.resolve_left hx
    have omit77637 : 77637∉xs := by intro hz; exact conflict3697 hz ha
    have omit77638 : 77638∉xs := by intro hz; exact conflict3529 hz hb
    exact (hg 77637 (by decide) (by decide)).elim omit77637 omit77638
  have force121417 : 121417∈xs := by
    apply Classical.byContradiction
    intro hx
    have ga := hg 121416 (by decide) (by decide)
    have gb := hg 121417 (by decide) (by decide)
    have ha : 121416∈xs := ga.resolve_right hx
    have hb : 121418∈xs := gb.resolve_left hx
    have omit60708 : 60708∉xs := by intro hz; exact conflict5059 hz ha
    have omit60709 : 60709∉xs := by intro hz; exact conflict5519 hz hb
    exact (hg 60708 (by decide) (by decide)).elim omit60708 omit60709
  have step0 : 155275∈xs := force155275
  have drop0 : 149064∉xs := by intro hh; exact conflict6211 hh step0
  have step1 : 149065∈xs := (hg 149064 (by decide) (by decide)).resolve_left drop0
  have drop1 : 153324∉xs := by intro hh; exact conflict4259 step1 hh
  have step2 : 153325∈xs := (hg 153324 (by decide) (by decide)).resolve_left drop1
  have drop2 : 85862∉xs := by intro hh; exact conflict6133 hh step2
  have step3 : 85861∈xs := (hg 85861 (by decide) (by decide)).resolve_right drop2
  have drop3 : 81342∉xs := by intro hh; exact conflict4519 hh step3
  have step4 : 81341∈xs := (hg 81341 (by decide) (by decide)).resolve_right drop3
  have drop4 : 150168∉xs := by intro hh; exact conflict6257 step4 hh
  have step5 : 150167∈xs := (hg 150167 (by decide) (by decide)).resolve_right drop4
  have drop5 : 97935∉xs := by intro hh; exact conflict6529 hh step5
  have step6 : 97936∈xs := (hg 97935 (by decide) (by decide)).resolve_left drop5
  have drop6 : 153025∉xs := by intro hh; exact conflict6121 step6 hh
  have step7 : 153026∈xs := (hg 153025 (by decide) (by decide)).resolve_left drop6
  have drop7 : 144972∉xs := by intro hh; exact conflict4027 hh step7
  have step8 : 144971∈xs := (hg 144971 (by decide) (by decide)).resolve_right drop7
  have drop8 : 119976∉xs := by intro hh; exact conflict4999 hh step8
  have step9 : 119975∈xs := (hg 119975 (by decide) (by decide)).resolve_right drop8
  have drop9 : 76784∉xs := by intro hh; exact conflict4799 hh step9
  have step10 : 76785∈xs := (hg 76784 (by decide) (by decide)).resolve_left drop9
  have drop10 : 97261∉xs := by intro hh; exact conflict5119 step10 hh
  have step11 : 97262∈xs := (hg 97261 (by decide) (by decide)).resolve_left drop10
  have drop11 : 75157∉xs := by intro hh; exact conflict4421 hh step11
  have step12 : 75156∈xs := (hg 75156 (by decide) (by decide)).resolve_right drop11
  have drop12 : 68893∉xs := by intro hh; exact conflict6263 hh step12
  have step13 : 68892∈xs := (hg 68892 (by decide) (by decide)).resolve_right drop12
  have drop13 : 86115∉xs := by intro hh; exact conflict5741 step13 hh
  have step14 : 86114∈xs := (hg 86114 (by decide) (by decide)).resolve_right drop13
  have drop14 : 104567∉xs := by intro hh; exact conflict6151 step14 hh
  have step15 : 104568∈xs := (hg 104567 (by decide) (by decide)).resolve_left drop14
  have drop15 : 130710∉xs := by intro hh; exact conflict4357 step15 hh
  have step16 : 130709∈xs := (hg 130709 (by decide) (by decide)).resolve_right drop15
  have drop16 : 107977∉xs := by intro hh; exact conflict5683 hh step16
  have step17 : 107978∈xs := (hg 107977 (by decide) (by decide)).resolve_left drop16
  have drop17 : 91366∉xs := by intro hh; exact conflict4153 hh step17
  have step18 : 91365∈xs := (hg 91365 (by decide) (by decide)).resolve_right drop17
  have drop18 : 121820∉xs := by intro hh; exact conflict6091 step18 hh
  have step19 : 121821∈xs := (hg 121820 (by decide) (by decide)).resolve_left drop18
  have drop19 : 139224∉xs := by intro hh; exact conflict5801 step19 hh
  have step20 : 139225∈xs := (hg 139224 (by decide) (by decide)).resolve_left drop19
  have drop20 : 66828∉xs := by intro hh; exact conflict5569 hh step20
  have step21 : 66827∈xs := (hg 66827 (by decide) (by decide)).resolve_right drop20
  have drop21 : 145447∉xs := by intro hh; exact conflict3931 step21 hh
  have step22 : 145446∈xs := (hg 145446 (by decide) (by decide)).resolve_right drop21
  have drop22 : 65797∉xs := by intro hh; exact conflict3463 hh step22
  have step23 : 65796∈xs := (hg 65796 (by decide) (by decide)).resolve_right drop22
  have drop23 : 148041∉xs := by intro hh; exact conflict5483 step23 hh
  have step24 : 148040∈xs := (hg 148040 (by decide) (by decide)).resolve_right drop23
  have drop24 : 85123∉xs := by intro hh; exact conflict3701 hh step24
  have step25 : 85122∈xs := (hg 85122 (by decide) (by decide)).resolve_right drop24
  have drop25 : 137141∉xs := by intro hh; exact conflict4729 step25 hh
  have step26 : 137140∈xs := (hg 137140 (by decide) (by decide)).resolve_right drop25
  have drop26 : 123426∉xs := by intro hh; exact conflict6857 hh step26
  have step27 : 123425∈xs := (hg 123425 (by decide) (by decide)).resolve_right drop26
  have drop27 : 148110∉xs := by intro hh; exact conflict4937 step27 hh
  have step28 : 148111∈xs := (hg 148110 (by decide) (by decide)).resolve_left drop27
  have drop28 : 136102∉xs := by intro hh; exact conflict4003 hh step28
  have step29 : 136101∈xs := (hg 136101 (by decide) (by decide)).resolve_right drop28
  have drop29 : 123139∉xs := by intro hh; exact conflict6481 hh step29
  have step30 : 123138∈xs := (hg 123138 (by decide) (by decide)).resolve_right drop29
  have drop30 : 75251∉xs := by intro hh; exact conflict6841 hh step30
  have step31 : 75252∈xs := (hg 75251 (by decide) (by decide)).resolve_left drop30
  have drop31 : 94065∉xs := by intro hh; exact conflict6271 step31 hh
  have step32 : 94064∈xs := (hg 94064 (by decide) (by decide)).resolve_right drop31
  have drop32 : 123459∉xs := by intro hh; exact conflict5879 step32 hh
  have step33 : 123460∈xs := (hg 123459 (by decide) (by decide)).resolve_left drop32
  have drop33 : 111114∉xs := by intro hh; exact conflict6173 hh step33
  have step34 : 111113∈xs := (hg 111113 (by decide) (by decide)).resolve_right drop33
  have drop34 : 106282∉xs := by intro hh; exact conflict4831 hh step34
  have step35 : 106283∈xs := (hg 106282 (by decide) (by decide)).resolve_left drop34
  have drop35 : 147872∉xs := by intro hh; exact conflict4621 step35 hh
  have step36 : 147873∈xs := (hg 147872 (by decide) (by decide)).resolve_left drop35
  have drop36 : 67215∉xs := by intro hh; exact conflict4481 hh step36
  have step37 : 67214∈xs := (hg 67214 (by decide) (by decide)).resolve_right drop36
  have drop37 : 91219∉xs := by intro hh; exact conflict4801 step37 hh
  have step38 : 91220∈xs := (hg 91219 (by decide) (by decide)).resolve_left drop37
  have drop38 : 114025∉xs := by intro hh; exact conflict4561 step38 hh
  have step39 : 114024∈xs := (hg 114024 (by decide) (by decide)).resolve_right drop38
  have drop39 : 61763∉xs := by intro hh; exact conflict4751 hh step39
  have step40 : 61764∈xs := (hg 61763 (by decide) (by decide)).resolve_left drop39
  have drop40 : 118381∉xs := by intro hh; exact conflict5147 step40 hh
  have step41 : 118382∈xs := (hg 118381 (by decide) (by decide)).resolve_left drop40
  have drop41 : 64572∉xs := by intro hh; exact conflict5381 hh step41
  have step42 : 64571∈xs := (hg 64571 (by decide) (by decide)).resolve_right drop41
  have drop42 : 139076∉xs := by intro hh; exact conflict4967 step42 hh
  have step43 : 139075∈xs := (hg 139075 (by decide) (by decide)).resolve_right drop42
  have drop43 : 77882∉xs := by intro hh; exact conflict5563 hh step43
  have step44 : 77881∈xs := (hg 77881 (by decide) (by decide)).resolve_right drop43
  have drop44 : 106574∉xs := by intro hh; exact conflict4099 step44 hh
  have step45 : 106573∈xs := (hg 106573 (by decide) (by decide)).resolve_right drop44
  have drop45 : 125380∉xs := by intro hh; exact conflict6269 step45 hh
  have step46 : 125381∈xs := (hg 125380 (by decide) (by decide)).resolve_left drop45
  have drop46 : 138579∉xs := by intro hh; exact conflict6599 step46 hh
  have step47 : 138578∈xs := (hg 138578 (by decide) (by decide)).resolve_right drop46
  have drop47 : 100784∉xs := by intro hh; exact conflict6299 hh step47
  have step48 : 100785∈xs := (hg 100784 (by decide) (by decide)).resolve_left drop47
  have drop48 : 60471∉xs := by intro hh; exact conflict6719 hh step48
  have step49 : 60470∈xs := (hg 60470 (by decide) (by decide)).resolve_right drop48
  have drop49 : 90705∉xs := by intro hh; exact conflict6047 step49 hh
  have step50 : 90704∈xs := (hg 90704 (by decide) (by decide)).resolve_right drop49
  have drop50 : 124718∉xs := by intro hh; exact conflict5669 step50 hh
  have step51 : 124719∈xs := (hg 124718 (by decide) (by decide)).resolve_left drop50
  have drop51 : 59390∉xs := by intro hh; exact conflict5939 hh step51
  have step52 : 59389∈xs := (hg 59389 (by decide) (by decide)).resolve_right drop51
  have drop52 : 75586∉xs := by intro hh; exact conflict5399 step52 hh
  have step53 : 75585∈xs := (hg 75585 (by decide) (by decide)).resolve_right drop52
  have drop53 : 110858∉xs := by intro hh; exact conflict5039 step53 hh
  have step54 : 110859∈xs := (hg 110858 (by decide) (by decide)).resolve_left drop53
  have drop54 : 121417∉xs := by intro hh; exact conflict5279 step54 hh
  exact drop54 force121417
#print axioms rosa_55_row_conflict
end Erdos287
