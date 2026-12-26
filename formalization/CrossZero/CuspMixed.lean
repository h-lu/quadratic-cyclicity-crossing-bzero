module

public import CrossZero.CuspPeakRank

@[expose] public section

/-! Commuting the parameter derivative with the derivative in a
fixed time label, for the actual logarithmic attenuation on its live side. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

lemma last_partial {G : Foot → ℝ} (hg : DifferentiableAt ℝ G x) :
    Saddle.lastD G x = fderiv ℝ G x (0,1) :=
  (hg.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv

lemma switch_partial {G : Foot → ℝ} (hg : ContDiffAt ℝ 2 G x) (θ : ℝ)
    {d : ℝ} (hd : HasDerivAt (Saddle.lastD G ∘ slide x θ) d 0) :
    HasDerivAt (fun t => paramD G θ (x.1,t)) d x.2 := by
  have hh := ((hg.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  have ht := hh.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  have hs := hh.comp_hasDerivAt_of_eq 0 (slide_d x θ) (slide_zero x θ).symm
  have he := (hs.clm_apply (hasDerivAt_const _ ((0,1) : Foot)))
  have he' : d = fderiv ℝ (fderiv ℝ G) x (direction θ,0) (0,1) := by
    simp only [map_zero,add_zero] at he
    apply hd.unique
    refine he.congr_of_eventuallyEq ?_
    have h' : Tendsto (slide x θ) (𝓝 0) (𝓝 x) := by
      simpa only [slide_zero] using (slide_d x θ).continuousAt.tendsto
    filter_upwards [h'.eventually (hg.eventually (by simp))] with s hu
    exact last_partial (hu.differentiableAt (by norm_num))
  rw [he',(hg.isSymmSndFDerivAt (by simp)).eq]
  have h₁ := ht.clm_apply (hasDerivAt_const _ ((direction θ,0) : Foot))
  simp only [map_zero,add_zero] at h₁
  exact h₁

def attenuation (h : Pair W c v) (x : Foot) := Real.log (h.d.E x)

lemma attenuation_c (h : Pair W c v) (he : 0 < h.d.E x) :
    ContDiffAt ℝ 2 (attenuation h) x :=
  (h.d.smooth.contDiffAt.of_le (by norm_num : (2:ℕ∞ω) ≤ 16)).log he.ne'

lemma attenuation_eq (h : Pair W c v) : ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 →
    Saddle.lastD (attenuation h) x = (h.m x)⁻¹ := by
  filter_upwards [h.atten] with x hx he
  obtain ⟨ha,hb⟩ := hx he
  unfold Saddle.lastD attenuation
  rw [(hb.log ha.ne').deriv]
  rw [div_right_comm,div_self ha.ne',one_div]

lemma attenuation_jet (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 → ∀ θ,
      HasDerivAt (fun t => paramD (attenuation h) θ (x.1,t))
        (-(paramD h.m θ x)/h.m x^2) x.2 := by
  filter_upwards [eventually_eventually_nhds.mpr (attenuation_eq h),
    h.m_pos,h.d.positive,h.m_c.eventually (by simp),
    continuousAt_fst.eventually (h.e.smooth.eventually (by simp))]
    with x hx hp he hm ht hu θ
  apply switch_partial (attenuation_c h (he hu))
  have h₁ := partial_law (hm.differentiableAt (by norm_num)) θ
  have h₂ : (h.m ∘ slide x θ) 0 = h.m x := by simp
  have h₃ := h₁.inv (h₂.trans_ne (hp hu).ne')
  rw [h₂] at h₃
  refine h₃.congr_of_eventuallyEq ?_
  have hs : Tendsto (slide x θ) (𝓝 0) (𝓝 x) := by
    simpa only [slide_zero] using (slide_d x θ).continuousAt.tendsto
  have hc : ContinuousAt (fun x : Foot => h.e.edge x.1) x :=
    continuousAt_const.max (ht.continuousAt.comp (f := Prod.fst) continuousAt_fst)
  filter_upwards [hs.eventually hx,hs.eventually (hc.eventually_lt continuousAt_snd hu)]
    with t hi hl
  exact hi hl

end CrossZero.Cusp
