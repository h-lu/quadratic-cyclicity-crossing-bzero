module

public import CrossZero.TwinPhase

@[expose] public section

/-! Simultaneous simple stops yield an ascending, simple zero
for the actual field. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M β γ : ℝ} {x : Data}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}

lemma near_sign (h : Touch (bounded a k β γ) T) (hM : Fits M a k)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) (hf : a = 0 → f.L = g.L) :
    ∀ᶠ x in 𝓝 (ref a k β γ T), 0 < radius x →
      let p := read c x
      let Q := heightQ c (Z x)
      p.passes Q → p.D 1 Q = 0 → 0 ≤ p.α → 0 < p.phaseDefect → 2*|p.δ| ≤ p.phaseDefect →
      0 < p.α ∧ p.B < Bstar p.k ∧ 0 < deriv (p.D 1) Q := by
  have hg : γ < k := h.below f.entrance.reg
  filter_upwards [positive h hM f g hf,phase_near f.exit.scale hg a β T] with x hx hp hr
  intro p Q hv hz ha hm hd
  obtain ⟨hB,hu⟩ := hp hr
  have hs := mul_pos f.exit.scale hr
  have hq : 0 < mag x := pos_of_mul_pos_right
    (pos_of_mul_pos_right (hm.trans_le hu) (by norm_num)) hs.le
  have hδ : |drift x| ≤ c*radius x*mag x := le_of_mul_le_mul_left (hd.trans hu) (by norm_num)
  have ht : 0 ≤ tilt x := nonneg_of_mul_nonneg_right (ha.trans_eq (read_α c x)) hs
  have hz' : testD c (Z x) = 0 := by
    change p.D _ Q = 0
    rw [Params.D_factor,hz,mul_zero]
  obtain ⟨hb,hα,hN⟩ := hx hr hq ht hδ hv hz'
  obtain ⟨d,hp',he⟩ := hb.numerator_sign hr
  have hc : 0 < scaleD c (Z x) := pow_pos hs 2
  rw [Params.D_deriv_factor] at he
  exact ⟨(read_α c x).trans_gt (mul_pos hs hα),hB,
    pos_of_mul_pos_right (he.trans_gt (mul_pos hp' hN)) hc.le⟩

def coords (c h : ℝ) (p : Params) (u : ℝ) : Data :=
  (((((h/c,p.B/h^2),(p.k/h^2,h^2*u)),p.α/h),p.b/h),p.δ)

lemma coords_Z (c h : ℝ) (p : Params) (u : ℝ) :
    Z (coords c h p u) = fullZoom c h p u := rfl

end CrossZero.UpperArc.Twin

namespace CrossZero.UpperArc.Finite
open Twin
variable {ι : Type*} {F : Filter ι} {a k T b g : ℝ} {p : ι → Params} {h u : ι → ℝ}
  (s : Finite F p h u a k T)
include s

lemma twin_chart (c : ℝ) (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g)) :
    Tendsto (fun i => coords c (h i) (p i) (u i)) F (𝓝 (ref a k b g T)) := by
  have hd : Tendsto (fun i => (p i).δ) F (𝓝 0) := continuousAt_snd.snd.snd.snd.tendsto.comp s.field
  have hm : Tendsto (fun i => h i/c) F (𝓝 0) := by simpa using s.small.div_const c
  exact ((((hm.prodMk_nhds hg).prodMk_nhds
    (s.force.prodMk_nhds s.height)).prodMk_nhds s.tilt).prodMk_nhds hb).prodMk_nhds hd

theorem twin_sign (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g)) (ho : Touch (bounded a k b g) T) :
    ∀ᶠ i in F, (p i).passes (u i) → (p i).D 1 (u i) = 0 →
      0 ≤ (p i).α → 0 < (p i).phaseDefect → 2*|(p i).δ| ≤ (p i).phaseDefect →
      0 < (p i).α ∧ (p i).B < Bstar (p i).k ∧ 0 < deriv ((p i).D 1) (u i) := by
  obtain ⟨M,hM,B,w,he⟩ := pair a s.regular 3 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨r⟩⟩ := hc.exists
  obtain ⟨j,hj⟩ := symmetric_side f r
  filter_upwards [(s.twin_chart c hb hg).eventually (near_sign ho hM f j hj),s.pos] with i hi hp
  simpa only [Twin.read,coords_Z,fullZoom_field f.exit.scale hp,fullZoom_height f.exit.scale hp] using
    hi (div_pos hp f.exit.scale)

end CrossZero.UpperArc.Finite
