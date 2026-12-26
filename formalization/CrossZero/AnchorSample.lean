module

public import CrossZero.AnchorBatch

@[expose] public section

/-! Recover the power coordinate of every candidate from its actual
turn, and verify the hypotheses of the a priori localization. -/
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

def label (f : Shot w c v 1 J) (Y : ℝ → Space) (h : ℝ) : Plane :=
  (clock f id (fields Y) (heights Y) h,(Y h).1/h)

def sample (f : Shot w c v 1 J) (Y : ℝ → Space) (h : ℝ) :=
  peakPoint f id id (fields Y) (heights Y) h

lemma sample_eq (f : Shot w c v 1 J) (Y : ℝ → Space) (hh : 0 < h) :
    sample f Y h = view c h (label f Y h).1 (label f Y h).2 (Y h).2.1 := by
  simp [sample,peakPoint,family,scaleZ,atTime,view,label,fields,chosen,anchor,
    Params.α,Params.k,Params.b,Params.B,Params.δ,div_self hh.ne',neg_div,
    div_self (sq_pos_of_pos hh).ne']

lemma candidates (s : Batch (U : Filter ℝ) (fields Y) (heights Y))
    (q : Sizes (U : Filter ℝ) (fields Y) id id 1 β 0)
    (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :
    Candidates f g (U : Filter ℝ) (sample f Y) β := by
  have e := finite s
  have hp := s.peak_points e q f g
  have hr := sampled_ratios (s.peak_ratios e q c) (e.clock_limit f)
  refine ⟨⟨rfl,rfl,rfl,hr.lim,?_⟩,hp.mono fun _ hi => hi.both,?_,
    hp.mono fun _ hi => hi.num,?_⟩
  · filter_upwards [hp,e.pos] with h hh hi
    exact ⟨hh.pos,by rw [sample_eq f Y (h := h) hi]; rfl,hh.both.left.good.time⟩
  · filter_upwards [hp,s.triple] with h hh ht
    change scaledD f (peakPoint f id id (fields Y) (heights Y) h) = 0
    rw [scaledD,hh.field,hh.height]
    exact (ht.scaled _).1
  obtain ⟨A,hA⟩ := s.before
  refine ⟨A,?_⟩
  filter_upwards [hp,hA] with h hh ht
  unfold sample
  rw [hh.field,hh.height]
  exact ht

lemma localize (s : Batch (U : Filter ℝ) (fields Y) (heights Y))
    (q : Sizes (U : Filter ℝ) (fields Y) id id 1 β 0)
    (g : Shot w c v (-1) J) (hM : Fits B₀ 1 (-1)) (hs : b.Slow c)
    (hq : Bracket l u) (hn : powerAt f < n) :
    ∀ᶠ h in (U : Filter ℝ), label f Y h ∈ band n h ×ˢ Icc l u := by
  obtain ⟨hb,ht⟩ := (candidates s q f g).located hM hs hq hn
  filter_upwards [q.slow.eventually (Icc_mem_nhds hb.1 hb.2),ht] with h hi he
  change (label f Y h).1 ∈ band n (c*(h/c)) at he
  rw [mul_div_cancel₀ _ f.exit.scale.ne'] at he
  exact ⟨he,hi⟩

end CrossZero.Cusp.Anchor
