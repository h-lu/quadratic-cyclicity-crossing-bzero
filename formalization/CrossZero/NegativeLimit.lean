module

public import CrossZero.NegativeChain

@[expose] public section

/-! Full Hausdorff convergence of the power-law ovals to the finite
chain for a fixed negative base. The lower cutoff may move. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Negative
open Levels

variable {d Q l ε : ℝ} {z : Plane}

theorem level_eq (h : small d) (hb : Band (data d l) Q) :
    level (data d l) Q = cut (box d) (en d) (pot d Q) := by
  have he := pot_neg h hb.pos hb.upper
  have hl := hb.basic.lp
  have hp : 0 < 1+d := by linarith [h.1]
  ext z
  constructor
  · rintro hz
    have hq := level_pos hb.basic hz
    have he' : en d z = pot d Q := hz.2
    have hneg := he'.trans_lt he
    rw [en_eq h] at hneg
    have hl' := neg_of_mul_neg_right hneg (Real.rpow_pos_of_pos hq d).le
    have ha : q z < arc d z.1 := by linarith [(div_lt_iff₀ hp).mp hl']
    exact ⟨box_iff.mpr ⟨((arc_pos h).mp (hq.trans ha)).le,hq.le,hz.1.2⟩,he'⟩
  rintro ⟨hz,he'⟩
  change en d z = pot d Q at he'
  have hq := (box_iff.mp hz).2
  have hq' : 0 < q z := hq.1.lt_of_ne (by
    intro e
    rw [en_eq h,← e,Real.zero_rpow h.1.ne',zero_mul] at he'
    exact he.ne he'.symm)
  refine ⟨⟨?_,hq.2⟩,he'⟩
  by_contra! hn
  have ht := hb.basic.lt
  have hh := below_antitone hb.basic ⟨hq',(hn.trans ht).le⟩ ⟨hl,ht.le⟩ hn
  have hk : W (data d l) (q z) * (z.1^2/2) + V (data d l) (q z) = V (data d l) Q := he'
  linarith [hb.floor,mul_nonneg (W_pos (data d l) hq').le (show 0 ≤ z.1^2/2 by positivity)]

theorem converge (h : small d) (hε : 0 < ε) :
    ∀ᶠ Q in 𝓝[<] (top d), ∀ l, Band (data d l) Q →
      cycleHausdorffDist ((ref (data d l)).rootOrbit Q) (chain (d/2)) < ε := by
  have hk : IsCompact (box d) := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ (box d) := (convex_Icc _ _).prod (convex_Icc _ _)
  filter_upwards [(pot_last h).eventually
    (Levels.converge hk hc (en_cont h) (accessible h) hε)] with Q hQ l hb
  rw [ref_oval hb,level_eq h hb,← zero_chain h]
  exact hQ (pot_neg h hb.pos hb.upper).le

end CrossZero.Power.Negative
