module

public import CrossZero.UpperReal

@[expose] public section

/-! Solve for the scaled duration of travel to a fixed projected
normal level. The implicit derivative is evaluated on the limiting
trajectory. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Section
open Horizontal
variable {n : ℕ} {K : Set BasePoint} {v c a k s T M : ℝ} {b : Chart K n}

def evaluate (c : ℝ) (x : Trial) := (x.1.1,trial c x)
def equation (b : Chart K n) (c v : ℝ) (x : Trial) :=
  normal b c x.1.1 (trial c x) - v

namespace Cut
variable (h : Cut b c v a k T s)
include h

lemma eval_c : ContDiffAt ℝ (n+1:ℕ) (evaluate c) ((atLimit a k,T),s) :=
  contDiffAt_fst.fst.prodMk (trial_c c h.reg h.part n).1

lemma eq_c : ContDiffAt ℝ (n+1:ℕ) (equation b c v) ((atLimit a k,T),s) := by
  have ht : (trial c ((atLimit a k,T),s)).1 < 0 := by
    rw [trial_limit c h.reg h.part]
    exact h.reg.trace_left a h.part.1
  exact ((normal_c b c (atLimit a k) ht).comp _ (f := evaluate c) h.eval_c).sub contDiffAt_const

lemma eq0 : equation b c v ((atLimit a k,T),s) = 0 := by
  rw [equation,trial_limit c h.reg h.part]
  exact sub_eq_zero.mpr h.level

lemma eq_deriv : ∃ d < 0, HasDerivAt (fun t => equation b c v ((atLimit a k,T),t)) d s := by
  obtain ⟨d,hd,he⟩ := h.transverse
  refine ⟨d,hd,(he.sub_const v).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds h.part.1 h.part.2] with t ht
  rw [equation,trial_limit c h.reg ht]
  rfl

theorem duration :
    ∃ τ : Family → ℝ, τ (atLimit a k,T) = s ∧ ContDiffAt ℝ (n+1:ℕ) τ (atLimit a k,T) ∧
      ∀ᶠ x : Family in 𝓝 (atLimit a k,T), normal b c x.1 (trial c (x,τ x)) = v := by
  obtain ⟨d,hd,he⟩ := h.eq_deriv
  obtain ⟨τ,hτ,hc,ht,_⟩ := Saddle.implicit_finite (Nat.succ_pos _) h.eq_c h.eq0 he hd.ne
  exact ⟨τ,hτ,hc,ht.mono fun _ hx => sub_eq_zero.mp hx⟩

lemma label_near :
    ∀ᶠ x : Quad in 𝓝 (((a,k),T),s),
      label b c (embed x.1) (trial c ((embed x.1,x.1.2),x.2)) = foot x.1.1.1 x.1.1.2 x.1.2 := by
  filter_upwards [h.identity,interval_near h.reg h.part] with x hx hr
  rw [embed,trial_limit c hr.1 hr.2]
  exact hx

lemma actual_near (hc : 0 < c) :
    ∀ᶠ x : Trial in 𝓝 ((atLimit a k,T),s), 0 < x.1.1.m →
      0 < label b c x.1.1 (trial c x) ∧
      Above (x.1.1.actual c).field (upperTurn x.1.1.δ (x.1.2/(c*x.1.1.m)^2))
        (b.read c x.1.1 (x.1.1.m*label b c x.1.1 (trial c x)) (normal b c x.1.1 (trial c x))) := by
  have ht := h.eval_c.continuousAt.tendsto
  change Tendsto (evaluate c) _ (𝓝 (atLimit a k,trial c ((atLimit a k,T),s))) at ht
  rw [trial_limit c h.reg h.part] at ht
  have hr : ContinuousAt (fun x : Trial => (x.1.1.k,x.1.2)) ((atLimit a k,T),s) :=
    continuousAt_fst.fst.snd.fst.fst.prodMk continuousAt_fst.snd
  filter_upwards [(trial_c c h.reg h.part n).2,ht.eventually h.valid,
    ht.eventually (continuousAt_snd.fst.eventually (gt_mem_nhds (h.reg.trace_left a h.part.1))),
    hr.eventually h.reg.near,continuousAt_snd.eventually (lt_mem_nhds h.part.1)]
    with x hx hv hx' hr' hs hm
  have hl : (trial c x).1 < 0 := hx'
  refine ⟨label_pos b c _ hl,?_⟩
  rw [read b hc hm hl hv]
  obtain ⟨w,hw,he⟩ := hx
  rw [he]
  exact actual_arc hc hm hr' hs hw

end Cut
end CrossZero.UpperArc.Section
