module

public import CrossZero.PoleRatio

@[expose] public section

/-! The sign of the differentiated ratio is stable because the
positive exponent survives while t times the smooth derivative vanishes. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}
open Center Fiber
open Peak (atTime adjustTime Inside)
variable {G A m n : ℝ}

def ν (y : Input) := (J:ℝ)*g.u.expo (zoom (revZ (chartZ c y.1))).1

lemma W_power (y : Input) (hs : 0 < s) : W g (y,s) = s^(ν g y) := by
  change (max s 0)^(ν g y) = _
  rw [max_eq_left hs.le]

lemma ν_c (G A : ℝ) : ContinuousAt (ν g) (base a G A) ∧ 0 < ν g (base a G A) := by
  have ht := ((zoom_c (s := 1)).continuous.comp (revZ_c (s := 1)).continuous).continuousAt.comp
    (x := base a G A) (f := fun y : Input => chartZ c y.1)
    ((chartZ_c c a 1 0 G A 1).continuousAt.comp (x := base a G A) (f := Prod.fst) continuousAt_fst)
  have he : (zoom (revZ (chartZ c (base a G A).1))).1 = ref (-a) := by
    change (zoom (revZ (chartZ c (origin a 1 0 G A,0)))).1 = _
    rw [chartZ_origin,revZ_zoom,zoom_tip (p := Center.profile a 1 G A) rfl rfl rfl,tip_swap];rfl
  refine ⟨continuousAt_const.mul (g.u.expo_c.continuousAt.comp_of_eq (f := fun y : Input =>
    (zoom (revZ (chartZ c y.1))).1) ht.fst he),?_⟩
  rw [ν,he]
  exact lt_trans (by norm_num) g.order

lemma decreasing (G A : ℝ) :
    ∀ᶠ y in 𝓝 (start a G A), 0 < y.2 → deriv (fun t => ratio f g (y.1,t)) y.2 < 0 := by
  obtain ⟨hc,hp,_⟩ := positive f g G A
  obtain ⟨hν,hn⟩ := ν_c g G A
  let R (y : Args) := ν g y.1 * unit f g y + y.2 * lastD (unit f g) y
  have hh : ContinuousAt R (start a G A) :=
    ((hν.comp (x := start a G A) (f := Prod.fst) continuousAt_fst).mul hc.continuousAt).add
      (continuousAt_snd.mul (lastD_smooth (n := 4) hc).continuousAt)
  have hr : 0 < R (start a G A) := by
    unfold R
    rw [show (start a G A).2 = 0 from rfl,zero_mul,add_zero]
    exact mul_pos hn hp
  filter_upwards [hc.eventually (by simp),hh.eventually (lt_mem_nhds hr)] with y hc hy hs
  have hd := ((Real.hasDerivAt_rpow_const (p := ν g y.1) (Or.inl hs.ne')).mul
    (lastD_eq (n := 4) hc)).const_sub (V (E₀ g) y.1/U (E₀ g) y.1)
  have he : HasDerivAt (fun t => ratio f g (y.1,t)) (-(y.2^(ν g y.1)/y.2 * R y)) y.2 := by
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [Real.rpow_sub_one hs.ne']
      unfold R
      field_simp
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [ratio,W_power g y.1 ht];rfl
  rw [he.deriv]
  exact neg_neg_of_pos (mul_pos (div_pos (rpow_pos_of_pos hs _) hs) hy)

lemma monotone (G A : ℝ) : ∀ᶠ y in 𝓝 (start a G A), 0 < rad y.1.1.1 → 0 < y.2 →
    Small y.1 → deriv (fun t => ratio f g (y.1,t)) y.2 < 0 ∧
      ∃ e < 0, comparison f g (atTime (chartZ c y.1.1) y.2) =
        e*(y.1.1.1.2+y.1.1.1.1.2*ratio f g y) := by
  filter_upwards [(positive f g G A).2.2,rest_E g G A,rest_V f g G A,decreasing f g G A]
    with y hp he hv hd hr hs h
  exact ⟨hd hs,_,neg_neg_of_pos hp.2,expansion f g hp.1 hp.2 (he hr) (hv hr hs) h⟩

end CrossZero.UpperArc.Pole
