module

public import CrossZero.CornerOutgoing

@[expose] public section

/-! Smooth right foot in the same horizontal coordinates used to
compute the actual return. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Frame
variable (r : Frame c) {e : End c} (d : Factor e r.g)
structure Landing (b : Chart K (n+1)) (κ v : ℝ) where
  R : Family → ℝ
  smooth : ContDiffAt ℝ 10 R tip
  value : R tip = 1
  positive : 0 < lastD R tip
  aligned : ∀ᶠ x in 𝓝 start, Triangle.On c x.1 x.2 → R (x.1.flip,0) = x.2.2.2
  move : ∀ᶠ x in 𝓝 tip, 0 < x.1.m →
    Above (x.1.flip.actual c).field (r.exit d κ x) (b.read c x.1.flip (x.1.m*R x) v)

namespace Right
variable {r} {d : Factor e r.g} (h : r.Right d κ)
include h

lemma triangle : ∀ᶠ x in 𝓝 start, Triangle.On c x.1 x.2 →
    barrier x.2.1 x.2.2.2 (r.out d κ (x.1.flip,0)) = 0 := by
  have ht : Tendsto (fun x : Triangle.Info => x.1.flip) (𝓝 start) (𝓝 origin) :=
    flip_t.comp (show Tendsto (Prod.fst : Triangle.Info → Settings)
      (𝓝 start) (𝓝 rightP) from continuousAt_fst)
  filter_upwards [h.line,ht.eventually h.axis] with x hx hy ho
  have hh := sub_eq_zero.mp (hx ho)
  have hz : x.1.δ = 0 := Triangle.drift ho
  have hl : 0 < x.2.2.2 := Triangle.sign ho
  change barrier _ _ (Params.reflect (point c x.1.flip (r.back (r.stage d κ (x.1.flip,0))).2)) = 0
  rw [r.stage_zero,hy,hh]
  simp only [Params.reflect,point,barrier,Peak.d,Settings.flip_δ,hz,neg_zero,mul_zero,zero_mul,
    _root_.sub_zero]
  have hk := h.pos
  field_simp
  ring

lemma landing (hn : 8 ≤ n) (g : Bridge.Passage b c v (-1) 0 1 (1/κ)) (hg : Bridge.Aligned g) :
    Nonempty (r.Landing d b κ v) := by
  have h₀ : r.launch d κ tip = Bridge.init (-1) 0 1 (1/κ) := Prod.ext flip_origin h.out0
  have hl : ContDiffAt ℝ 16 (r.launch d κ) tip :=
    (Settings.flip_c.contDiffAt.comp tip (f := Prod.fst) contDiffAt_fst).prodMk h.out_c
  have hs := g.smooth
  have hm := g.moves
  rw [← h₀] at hs hm
  let L := g.L ∘ r.launch d κ
  have hf : Tendsto (fun x : Triangle.Info => (x.1.flip,(0:ℝ))) (𝓝 start) (𝓝 tip) :=
    (flip_t.comp (show Tendsto (Prod.fst : Triangle.Info → Settings)
      (𝓝 start) (𝓝 rightP) from continuousAt_fst)).prodMk_nhds tendsto_const_nhds
  have ht : Tendsto (fun x : Triangle.Info => (r.launch d κ (x.1.flip,0),x.2)) (𝓝 start)
      (𝓝 (Bridge.init (-1) 0 1 (1/κ),(0,-(-1:ℝ),(1:ℝ)))) := by
    rw [← h₀]
    exact (hl.continuousAt.tendsto.comp hf).prodMk_nhds continuousAt_snd
  refine ⟨⟨L,(hs.of_le (by exact_mod_cast (show 10 ≤ n+2 by omega))).comp _
    (hl.of_le (by norm_num)),?_,?_,?_,hl.continuousAt.eventually hm⟩⟩
  · rw [show L tip = g.L (r.launch d κ tip) from rfl,h₀,g.value]
  case refine_3 =>
    filter_upwards [ht.eventually hg,h.triangle] with x hx hy ho
    apply hx _ (hy ho)
    change Triangle.On c x.1.flip.flip x.2
    rwa [Settings.flip_flip]
  obtain ⟨A,hp,hA,hf'⟩ := g.offset
  rw [← h.out0] at hp hA hf'
  obtain ⟨V,hv,hv',he⟩ := h.offset
  let m (w : ℝ) := r.out d κ (origin,w)
  have hc' : ContDiffAt ℝ 16 m 0 := h.out_c.comp (0:ℝ) (f := fun w => (origin,w)) (by fun_prop)
  have hd : DifferentiableAt ℝ (A ∘ m) 0 :=
    (hA.differentiableAt (by simp)).comp 0 (f := m) (hc'.differentiableAt (by norm_num))
  have hV := (((hasDerivAt_id' (0:ℝ)).mul hv.hasDerivAt).mul hd.hasDerivAt).const_add 1
  have hh : HasDerivAt (fun w => L (origin,w)) (V 0*A (m 0)) 0 := by
    apply (hV.congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [hc'.continuousAt.eventually hf',he] with w hw hw'
    change g.L (origin.flip,m w) = 1+w*V w*A (m w)
    rw [flip_origin];change g.L (atLimit (-1) 0,m w) = _;rw [hw,show off 0 1 (m w) = w*V w from hw']
  exact hh.deriv.trans_gt (mul_pos hv' hp)

lemma landings (hn : 8 ≤ n) (hc : 0 < c)
    (he : Section.near b c rightP (UpperArc.line 0 1 0)) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (r.Landing d b κ v) := by
  have hr : Ray (-1) 0 1 := ⟨one_pos,by norm_num [cubic]⟩
  have ht : Regular 0 (1/κ) := ⟨one_div_pos.mpr h.pos,by simp [base]⟩
  filter_upwards [Bridge.aligned hr (by norm_num) ht he hc] with v hv
  obtain ⟨g,hg⟩ := hv
  exact h.landing hn g hg

end Right
end Frame
end CrossZero.UpperArc.Corner
