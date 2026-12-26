module

public import CrossZero.CuspCornerTest

@[expose] public section

/-! The corner chart covers every escaping triple. The selected
label tends to the tip and no uniform inverse at the tip is required. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {P : ι → Params} {H L u : ι → ℝ} {m β γ : ℝ} {V : Ultrafilter ι}

def cornerPoint (c : ℝ) (L H : ι → ℝ) (P : ι → Params) (T : ι → ℝ) (i : ι) :=
  Peak.atTime (Peak.family c L H P i) (T i)

structure CornerPoint (h : Pair W c v) (z : Zoom) (P : Params) (u : ℝ) : Prop where
  state : Stationary h z
  field : UpperArc.field c z = P
  height : h.Q (zoom z) = u

lemma Batch.corner_points (s : Batch F P u) (e : Escape F P H u 1 0)
    (q : Sizes F P H L m β γ) (h : Pair W c v) :
    ∃ T, Tendsto (cornerPoint c L H P T) F (𝓝 (0,((m,1),(0,β),(γ,0)),0)) ∧
      ∀ᶠ i in F, CornerPoint h (cornerPoint c L H P T i) (P i) (u i) := by
  let X := fun i => Escape.coord c H P i (Escape.clock H u i)
  have ht : Tendsto X F (𝓝 tip) := (e.chart c).prodMk_nhds e.clock_limit
  have hu : ∀ᶠ i in F, 0 < (X i).1.m ∧ 0 < (X i).2 ∧
      ((X i).1.actual c).regular (Equator.top c (X i)) := by
    filter_upwards [e.pos,e.endpoint,s.passes] with i hi hj hh
    refine ⟨div_pos hi h.scale,hj.1,?_⟩
    rw [show (X i).1.actual c = P i from physical_field h.scale hi (P i) 0]
    unfold X
    rw [Escape.level_eq P h.scale,hj.2]
    exact hh.1
  obtain ⟨Y,hy,he⟩ := h.cover ht hu
  let T := fun i => (Y i).2
  let Z := cornerPoint c L H P T
  let p : Settings := ((m,1),(0,β),(γ,0))
  have hf := e.scale_limit c q.small q.mass q.slow q.second
  have hz : Tendsto Z F (𝓝 (0,p,0)) :=
    hf.fst_nhds.prodMk_nhds (hf.snd_nhds.fst_nhds.prodMk_nhds hy.snd_nhds)
  have hr : Peak.Represents F P H c Z := Peak.represents h.scale q.pos
  refine ⟨T,hz,?_⟩
  filter_upwards [hr,hr.laws h.scale e.pos,e.endpoint,he,s.triple,hz.eventually
    (stationary h (p := p) rfl rfl rfl)] with i hi ⟨h₁,_,hP,_⟩ hh ⟨hl,hx,hq⟩ h₃ h₄
  have hy' : zoom (Z i) = Y i := Prod.ext (hi.2.trans hx.symm) rfl
  unfold X at hq
  rw [Escape.level_eq P h.scale,hh.2] at hq
  have hQ : h.Q (zoom (Z i)) = u i := (congrArg h.Q hy').trans hq
  refine ⟨h₄ ⟨⟨h₁,hy'.symm ▸ hl⟩,?_⟩ ?_,hP,hQ⟩
  · rw [hP,hQ];exact h₃.1
  rw [hP,hQ];exact h₃.2.2.2

lemma Batch.rank_corner (s : Batch (V : Filter ι) P u)
    (e : Escape (V : Filter ι) P (alphaScale P) u 1 0) :
    ∀ᶠ i in (V : Filter ι), Rank (base (P i)) (vars (P i) (u i)) := by
  obtain ⟨L,m,β,γ,q⟩ := s.sizes (Or.inr ⟨rfl,e⟩)
  obtain ⟨M,_,b,W,hw⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := hw.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  obtain ⟨T,hz,hs⟩ := s.corner_points e q g
  let p : Settings := ((m,1),(0,β),(γ,0))
  have h₁ := corner_estimate g rfl rfl rfl hz (hs.mono fun _ hi => hi.state)
  have h₂ := (Pair.zoom_t (p := p) rfl rfl rfl).comp hz
  have hh := h₁.rank (H := g.Q) (corner_join g) rfl hz (by
    filter_upwards [h₂.eventually (corner_compare g),hs] with i hi hj
    have ho := hj.state.valid.2
    rw [← actual_zoom] at ho
    exact hi hj.state.valid.1.2 ho _)
  filter_upwards [hh,hs] with i hi hj
  rw [← hj.field,← hj.height]
  exact hi

end CrossZero.Cusp
