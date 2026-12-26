module

public import CrossZero.LargeEntrance

@[expose] public section

/-! Large-scale smooth comparison after cancellation of log m.
The ordinary hypotheses in this chart do not depend on the two feet. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {M v c a k T : ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)} {p : Settings}

def farCompare (f : Side w c v a k T) (g : Side w c v (-a) k T) (z : Zoom) :=
  g.far (revZ z)-f.far z

lemma Far.smooth (h : Far p)
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ContDiffAt ℝ (n+1:ℕ) (farCompare f g) (0,p,T) :=
  (((g.far_c (p := p.flip) h.flip).comp (0,p,T) (f := revZ) revZ_c.contDiffAt).sub
    (f.far_c (p := p) h))

lemma Far.estimate (h : Far p) (hM : Fits M p.a p.k)
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ∃ C > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,T), 0 < z.1 → 0 < z.2.1.m → z.2.1.g = 1 →
      Both f g (zoom z) ∧ |testD c z - farCompare f g z| ≤ C*|z.2.1.δ| := by
  obtain ⟨C,hC,hf⟩ := f.large h hM
  obtain ⟨B,hB,hg⟩ := g.large (p := p.flip) h.flip hM.neg
  have ht : Tendsto revZ (𝓝 ((0:ℝ),p,T)) (𝓝 ((0:ℝ),p.flip,T)) :=
    (revZ_c (s := 1)).continuous.tendsto _
  refine ⟨B+C,add_pos hB hC,?_⟩
  filter_upwards [hf,ht.eventually hg] with z hx hy hr hm hu
  obtain ⟨hl,h₁⟩ := hx hr hm hu
  obtain ⟨hr',h₂⟩ := hy hr hm hu
  rw [revZ_zoom] at hr' h₂
  have hb : Both f g (zoom z) := ⟨hl,hr'⟩
  have hj := (abs_sub _ _).trans (add_le_add h₂ h₁)
  rw [show (revZ z).2.1.δ = -z.2.1.δ from rfl,abs_neg,← add_mul,largeCommon_rev] at hj
  refine ⟨hb,?_⟩
  rw [testD,← actual_zoom,heightQ,hb.action,farCompare]
  convert hj using 2
  change _ = g.action (scaleD c z) (swap (zoom z)) - (g.far (revZ z)+largeCommon c z)
    - (f.action (scaleD c z) (zoom z)-(f.far z+largeCommon c z))
  ring

lemma Far.value (h : Far p) (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    farCompare f g (0,p,T) = angular (-p.b) -
      (Real.log (foot (-p.a) p.k T)-Real.log (foot p.a p.k T)) := by
  have h₁ : g.far (0,p.flip,T) = angle p.flip-Real.log (foot (-p.a) p.k T) :=
    g.far0 (p := p.flip) h.flip.1 h.flip.2.2.1
  have h₂ : angle p.flip-angle p = angular (-p.b) :=
    angle_sub (p := p.flip) h.2.1 h.flip.2.2.2 h.2.1 (by simp)
  rw [farCompare,show revZ (0,p,T) = (0,p.flip,T) from rfl,h₁,f.far0 h.1 h.2.2.1,← h₂]
  ring

theorem Far.vanish (h : Far p) (hM : Fits M p.a p.k)
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,T), 0 < z.1 → 0 < z.2.1.m → z.2.1.g = 1 → z.2.1.δ = 0 →
      z.2.1.a = 0 → z.2.1.b = 0 → farCompare f g z = 0 ∧ numerator f g z = 0 := by
  obtain ⟨C,_,he⟩ := h.estimate hM f g
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,T)
  rw [zoom_zero h.2.2.1] at ht
  filter_upwards [he,ht.eventually (exact_center f g)] with z hz hx hr hm hg hd ha hb
  obtain ⟨hl,hh⟩ := hz hr hm hg
  have hp : ((zoom z).1.actual c).phaseDefect = 0 := by
    rw [actual_zoom]
    simp [Params.phaseDefect,field,Settings.actual,Params.α,Params.b,ha,hb]
  have hv := (hx (mul_pos hr hm) hp hd hl.passes').2 (scaleD c z)
  rw [actual_zoom] at hv
  have hu : testD c z = 0 := hv.self_of_nhds
  rw [hu,hd,abs_zero,mul_zero,zero_sub,abs_neg,abs_nonpos_iff] at hh
  obtain ⟨d,hpos,hd'⟩ := hl.numerator_sign hr
  have hn : deriv ((field c z).D (scaleD c z)) (heightQ c z) = 0 :=
    hv.deriv.self_of_nhds.trans (deriv_const _ _)
  rw [hd'] at hn
  exact ⟨hh,(mul_eq_zero.mp hn).resolve_left hpos.ne'⟩

end CrossZero.UpperArc
