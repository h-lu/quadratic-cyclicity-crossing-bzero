module

public import CrossZero.CornerLeftCut

@[expose] public section

/-! Project the incoming section at fixed positive normal level.
The centre identity uses validity along the entire limiting side. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (8+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}

structure Profile (r : Frame c) (b : Chart K (8+1)) (κ v : ℝ) where
  U : Family → ℝ
  smooth : ContDiffAt ℝ 10 U tip
  positive : 0 < U tip
  flight : ∀ᶠ x in 𝓝 tip, 0 < x.1.m → 0 < x.2 →
    Above (x.1.actual c).field (r.entry κ x) (b.read c x.1 (x.1.m*(x.2*U x)) v) ∧
      ∀ τ β l : ℝ, Triangle c x.1 τ β l → β < 0 → τ ≤ 0 →
        barrier τ l (point c x.1 (r.back (site κ x)).2) = 0 → x.2*U x = l

namespace Cut
variable (h : Cut r b κ u v) (hs : Start r κ)
include h hs

lemma normal_c : ContDiffAt ℝ 10 (normal r b κ) (tip,u) := by
  have hh := (show ∀ᶠ y in 𝓝 (edge c u), b.Valid y from h.valid).self_of_nhds.regular
  rw [← hs.state_ref h.run_pos] at hh
  exact (hh.comp _ (f := state r κ) ((hs.state_c h.pos h.run_pos).of_le (by norm_num))).snd.snd

lemma normal_near :
    (fun t => normal r b κ (tip,t)) =ᶠ[𝓝 u] axis b c := by
  have hc : ContinuousAt (run r κ) u := by
    unfold run;fun_prop (disch := exact h.pos.ne')
  filter_upwards [hc.eventually (lt_mem_nhds h.run_pos)] with t ht
  rw [normal,hs.state_ref ht,Chart.rect_eq]
  change (t-Horizontal.graph b.A (c,atFoot (atLimit 1 0,0)))*Real.exp _ = _
  rw [Section.graph_limit,_root_.sub_zero]
  rfl

lemma passage (hc : 0 < c) :
    ∀ᶠ y : Trial in 𝓝 (tip,u), 0 < y.1.1.m → 0 < y.1.2 →
    Above (y.1.1.actual c).field (r.entry κ y.1) (b.read c y.1.1
      (y.1.1.m*(y.1.2*gain r b κ y)) (normal r b κ y)) ∧
      ∀ τ β l : ℝ, Triangle c y.1.1 τ β l → β < 0 → τ ≤ 0 →
        barrier τ l (point c y.1.1 (r.back (site κ y.1)).2) = 0 → y.1.2*gain r b κ y = l := by
  have ht := (hs.state_c h.pos h.run_pos).continuousAt.tendsto
  rw [hs.state_ref h.run_pos] at ht
  have hz : Tendsto (fun y : Trial => (y.1.1,coord r κ y,vert r κ y)) (𝓝 (tip,u))
      (𝓝 (origin,(0:ℝ),u)) := by
    have h₁ := (hs.unit_c h.pos h.run_pos).continuousAt
    have h₂ := (continuousAt_fst.snd.mul h₁).tendsto
    change Tendsto (coord r κ) (𝓝 (tip,u)) (𝓝 (coord r κ (tip,u))) at h₂
    have he : coord r κ (tip,u) = 0 := zero_mul _
    rw [he] at h₂
    exact continuousAt_fst.fst.tendsto.prodMk_nhds (h₂.prodMk_nhds ht.snd_nhds.snd_nhds)
  have hd := (hs.den_c h.pos h.run_pos).continuousAt.tendsto
  rw [hs.den_ref h.run_pos] at hd
  filter_upwards [ht.eventually h.valid,hz.eventually h.extent,hd.eventually
    (lt_mem_nhds (one_div_pos.mpr h.pos)),(hs.stop_c h.pos h.run_pos).continuousAt.fst.eventually
    (lt_mem_nhds (hs.stop_ref h.run_pos).1),hs.flight h.pos h.run_pos hc] with y hy hh hd hp hf hm hw
  obtain ⟨hx,hr,hv⟩ := decode hw hp hd
  have he : Section.label b c y.1.1 (finish r κ y) = y.1.2*gain r b κ y := by
    rw [Section.label,hr,hv,gain,coord,mul_assoc]
  have hi := Section.read b hc hm hx (hv.symm ▸ hy)
  rw [he,Section.normal,hv] at hi
  obtain ⟨ha,hb⟩ := hf hm hw
  refine ⟨?_,fun τ β l ho hβ hτ hz' => ?_⟩
  · rw [← hi] at ha
    exact ha
  rw [← he]
  apply label_eq ho hβ hτ hx (one_div_pos.mpr (mul_pos hw hp)).le (hb _ _ _ ho hz')
  have hV : verticalScale (finish r κ y) = vert r κ y := congrArg Prod.snd (congrArg Prod.snd hv)
  rw [hr,hV]
  exact hh

theorem profile (hc : 0 < c) : Nonempty (Profile r b κ v) := by
  let F (y : Trial) := normal r b κ y-v
  have hF : ContDiffAt ℝ 10 F (tip,u) := (h.normal_c hs).sub contDiffAt_const
  have he := h.normal_near hs
  have h₀ : F (tip,u) = 0 := sub_eq_zero.mpr (he.self_of_nhds.trans h.level)
  have hd := ((axis_c b c).differentiable (by simp) u).hasDerivAt.congr_of_eventuallyEq he
  obtain ⟨t,ht,htc,he',_⟩ := implicit_finite (n := 10) (by decide) hF h₀
    (hd.sub_const v) h.slope.ne'
  let j (x : Family) := (x,t x)
  have hi : ContDiffAt ℝ 10 j tip := contDiffAt_id.prodMk htc
  have h₁ : j tip = (tip,u) := Prod.ext rfl ht
  have hk := hs.gain_c b h.pos h.run_pos
  have hp := hs.gain_pos b h.pos h.run_pos
  have hh := h.passage hs hc
  rw [← h₁] at hk hp hh
  refine ⟨⟨gain r b κ ∘ j,hk.comp _ hi,hp,?_⟩⟩
  filter_upwards [hi.continuousAt.eventually hh,he'] with x hx hv hm hw
  have hn : normal r b κ (j x) = v := sub_eq_zero.mp hv
  exact hn ▸ hx hm hw

end Cut
end Left
end CrossZero.UpperArc.Corner
