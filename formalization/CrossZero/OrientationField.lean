module

public import CrossZero.OrientationSmall

@[expose] public section

/-! Restore the original height derivative and the signed
quadratic defect. No choice of a positive logarithmic scale
changes the orientation. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace Params

def signedPhase (p : Params) := p.α*(p.B-Bstar p.k)
def directed (p : Params) (Q : ℝ) := p.signedPhase * deriv (p.D 1) Q < 0

lemma D_factor (p : Params) (d Q : ℝ) : p.D d Q = d*p.D 1 Q := by simp [D]

lemma D_deriv_factor (p : Params) (d Q : ℝ) :
    deriv (p.D d) Q = d*deriv (p.D 1) Q := by
  rw [show p.D d = fun x => d*p.D 1 x from funext (p.D_factor d),deriv_const_mul_field]

lemma directed.of_scale {p : Params} {d Q : ℝ} (hd : 0 < d)
    (h : p.signedPhase * deriv (p.D d) Q < 0) : p.directed Q := by
  rw [D_deriv_factor,mul_left_comm] at h
  exact neg_of_mul_neg_right h hd.le

lemma directed.simple {p : Params} {Q : ℝ} (h : p.directed Q) :
    deriv (p.D 1) Q ≠ 0 := right_ne_zero_of_mul h.ne

lemma directed.sign {p : Params} {Q : ℝ} (h : p.directed Q) (ha : 0 ≤ p.α) :
    0 < p.α ∧ p.B ≠ Bstar p.k ∧ (p.B-Bstar p.k)*deriv (p.D 1) Q < 0 := by
  rw [directed,signedPhase,mul_assoc] at h
  have hd := neg_of_mul_neg_right h ha
  exact ⟨ha.lt_of_ne (left_ne_zero_of_mul h.ne).symm,
    sub_ne_zero.mp (left_ne_zero_of_mul hd.ne),hd⟩

end Params
namespace UpperArc.Center
open Horizontal
variable {N : ℕ} {M v c a k T G A : ℝ} {x : Data}
  {b : Chart (outer M) (4+1)} {w : Weight b (N+1)}

lemma chartZ_signed (h : OK c x.1.1.1.1) :
    (field c (chartZ c x)).signedPhase = scale c x ^ 3 * coef x.1 := by
  rw [← actual_zoom,chartZ,raw_eq]
  change c*rad x.1*x.1.1.1.2 *
    (c^2*(rad x.1^2*x.1.1.2+star c x.1.1.1.1)-Bstar (coeff c x.1.1.1.1)) = _
  rw [← star_eq h,scale,coef]
  ring

lemma signed_direction {f : Side w c v a k T} {g : Side w c v (-a) k T}
    (h : OK c x.1.1.1.1) (hr : 0 < rad x.1) (hb : Both f g (zoom (chartZ c x)))
    (hn : coef x.1 * actionN f g x < 0) :
    (field c (chartZ c x)).directed (heightQ c (chartZ c x)) := by
  have hs : 0 < scale c x := mul_pos f.exit.scale hr
  obtain ⟨d,hd,he⟩ := hb.numerator_sign (z := chartZ c x) hr
  apply Params.directed.of_scale (d := scaleD c (chartZ c x)) (pow_pos hs 2)
  rw [chartZ_signed h,he]
  convert mul_neg_of_pos_of_neg (mul_pos (pow_pos hs 3) hd) hn using 1
  simp only [actionN,Function.comp_apply]
  ring

theorem ordinary_direction (hM : Fits M a k) (ho : BothOrd (profile a k G A) T)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (origin a k T G A,(0:ℝ)), 0 < rad x.1 →
      let p := field c (chartZ c x)
      let Q := heightQ c (chartZ c x)
      p.openTurn Q ∧ (0 < p.phaseDefect → |p.δ| ≤ p.phaseDefect → p.D 1 Q = 0 → p.directed Q) := by
  obtain ⟨C,hC,hv⟩ := ho.estimate hM f g
  obtain ⟨hd,hn⟩ := ordinary_coefficients hM ho f g
  obtain ⟨hu,hs⟩ := coeff_det f.entrance.reg ho
  have ht := chartZ_limit c a k T G A
  have hj := (zoom_c (s := 1)).continuous.continuousAt.tendsto.comp ht
  rw [zoom_zero (p := profile a k G A) rfl] at hj
  have hx : ContinuousAt (fun x : Data => x.1.1.1.1) (origin a k T G A,(0:ℝ)) := by fun_prop
  have hc : ContinuousAt (scale c) (origin a k T G A,(0:ℝ)) :=
    continuousAt_const.mul ((rad_c (n := 1)).continuous.continuousAt.comp continuousAt_fst)
  filter_upwards [ht.eventually hv,hd.orient hn hu hs hC c,hx.eventually (ok c k T),
    chartZ_defect f.exit.scale a k T G A,hj.eventually (open_near f g 0),
    hc.eventually (gt_mem_nhds (show scale c (origin a k T G A,0) < 1 by simp [scale]))]
    with x h₁ h₂ h₃ h₄ h₅ h₆ hr
  obtain ⟨hb,he⟩ := h₁ hr rfl
  have hm : 0 < (zoom (chartZ c x)).1.m := by simpa [zoom] using hr
  have hop := (h₅ hm).2.1.mpr hb
  simp only [Function.comp_apply,actual_zoom] at hop
  refine ⟨hop,fun hp hδ hz => signed_direction h₃ hr hb ?_⟩
  rw [h₄ hr] at hp hδ
  obtain ⟨hsize,hsmall⟩ := control (mul_pos f.exit.scale hr) h₆.le hp hδ
  have hz' : testD c (chartZ c x) = 0 := by rw [testD,Params.D_factor,hz,mul_zero]
  rw [hz',zero_sub,abs_neg] at he
  exact h₂ hr hsize hsmall he

end UpperArc.Center
end CrossZero
