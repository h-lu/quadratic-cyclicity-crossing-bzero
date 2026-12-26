module

public import CrossZero.AnchorSample

@[expose] public section

/-! Every physical high triple is in the shooting rectangle and on the
same implicit branch. This is needed for uniqueness in fixed cutoffs. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {U : Ultrafilter ℝ} {Y : ℝ → Space}

lemma identify (s : Batch (U : Filter ℝ) (fields Y) (heights Y))
    (q : Sizes (U : Filter ℝ) (fields Y) id id 1 β 0)
    (a : Graph f g σ) (hy : InBand (U : Filter ℝ) id (label f Y) β n) :
    ∀ᶠ h in (U : Filter ℝ),
      P c σ h (label f Y h) = fields Y h ∧ Q f σ h (label f Y h) = heights Y h := by
  have hd : Tendsto (fun h => (Y h).2.1) (U : Filter ℝ) (𝓝 0) :=
    s.field.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have ht := (hy.coord c).prodMk_nhds hd
  filter_upwards [s.peak_points (finite s) q f g,s.triple,hy.positive,ht.eventually a.unique]
    with h hp hh hi hu
  change 0 < h at hi
  change PeakPoint f g (sample f Y h) (fields Y h) (heights Y h) at hp
  have hz : G f g (zoom (sample f Y h)) = 0 := by
    have he : ((zoom (sample f Y h)).1.actual c).f (f.top (zoom (sample f Y h))) =
        G f g (zoom (sample f Y h)) := hp.both.value
    rw [actual_zoom,hp.field,hp.height,hh.2.1] at he
    exact he.symm
  rw [sample_eq f Y hi,zoom_view] at hz
  have he : σ (input c h (label f Y h)) = (Y h).2.1 := hu.mp hz
  have hv : pack c σ h (label f Y h) = sample f Y h := by
    rw [sample_eq f Y hi,pack,he]
  rw [Q,← pack_field f.exit.scale,← pack_zoom,hv]
  exact ⟨hp.field,hp.height⟩

lemma capture (r : Cutoffs ε M) (a : Graph f g σ) (hM : Fits B₀ 1 (-1))
    (hs : b.Slow c) (hq : Bracket l u) (hn : powerAt f < n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y, InRange ε M (anchor h) y →
      ∃ x, Node f σ h l u n x ∧ dataAt f σ h x = y := by
  apply Peak.by_ultra_forall
  intro U hU Y hY
  have s := batch r hU hY
  obtain ⟨β,q⟩ := size s
  have hi := localize s q g hM hs hq hn
  have hy : InBand (U : Filter ℝ) id (label f Y) β n := ⟨tendsto_id.mono_left hU,
    q.slow,hi.mono fun _ hh => hh.1,by exact_mod_cast zero_lt_one.trans ((power_gt f).trans hn)⟩
  filter_upwards [hi,identify s q a hy,s.triple] with h hh ⟨hp,hu⟩ ht
  refine ⟨label f Y h,⟨hh,?_⟩,?_⟩
  · rw [eqD,score,hp,hu]
    exact ht.2.2
  rw [dataAt,hp,hu]
  rfl

end CrossZero.Cusp.Anchor
