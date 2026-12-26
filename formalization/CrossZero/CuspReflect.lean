module

public import CrossZero.CuspSplit

@[expose] public section

/-! Reflection exchanges the two genuine first shots. It transports the
equations and the three nearby simple closed turns at once. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

open Mixed UpperArc Saddle
variable {p : Params} {Q : ℝ} {x y : Space}

def mirror (x : Space) : Space := (x.1,x.2.1,-x.2.2)
def swap (y : Space) : Space := (-y.1,-y.2.1,y.2.2)

@[simp] lemma mirror_mirror (x : Space) : mirror (mirror x) = x := by simp [mirror]
@[simp] lemma swap_swap (y : Space) : swap (swap y) = y := by simp [swap]

@[fun_prop] lemma mirror_smooth {n : ℕ∞ω} : ContDiff ℝ n mirror := by unfold mirror;fun_prop
@[fun_prop] lemma swap_smooth {n : ℕ∞ω} : ContDiff ℝ n swap := by unfold swap;fun_prop
@[simp] lemma base_rev (p : Params) : base (rev p) = mirror (base p) := rfl
@[simp] lemma vars_rev (p : Params) (Q : ℝ) : vars (rev p) Q = swap (vars p Q) := rfl

lemma rev_f (p : Params) : (rev p).f = -p.f := by
  ext t
  simp only [Params.f,FR_eq,rev_rev,Pi.neg_apply,neg_sub]

lemma open_rev (h : p.openTurn Q) : (rev p).openTurn Q := by
  have h' : OpenSpan p Q Q := ⟨le_rfl,fun _ ht => (le_antisymm ht.2 ht.1).symm ▸ h⟩
  exact h'.flip.left

lemma Triple.flip (h : Triple p Q) : Triple (rev p) Q := by
  exact ⟨open_rev h.1,by simp [rev_f,h.2.1],by simp [rev_D,h.2.2.1],
    by rw [rev_D,deriv.neg,h.2.2.2,neg_zero]⟩

lemma Solves.flip (h : Solves x y) : Solves (mirror x) (swap y) :=
  Triple.flip (p := chosen x y.1 y.2.1) (Q := y.2.2) h

lemma simple_rev (h : p.simpleRoot Q) : (rev p).simpleRoot Q :=
  ⟨h.1,open_rev h.2.1,by simp [rev_f,h.2.2.1],by simp [rev_D,h.2.2.2]⟩

lemma Splits.flip (h : Splits p Q) : Splits (rev p) Q := by
  intro U hU
  have hc : ContinuousAt (fun z : Params × ℝ => (rev z.1,z.2)) (p,Q) :=
    ((rev_smooth (n := 1)).continuous.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  obtain ⟨p',hp,u,hu,hu'⟩ := h _ (hc.preimage_mem_nhds hU)
  exact ⟨rev p',congrArg mirror hp,u,hu,fun i => ⟨(hu' i).1,simple_rev (hu' i).2⟩⟩

lemma LocalBranch.flip (h : LocalBranch x y) : LocalBranch (mirror x) (swap y) := by
  obtain ⟨g,hg,he,hr,hl⟩ := h
  have hm : Tendsto mirror (𝓝 (mirror x)) (𝓝 x) := by
    simpa only [mirror_mirror] using (mirror_smooth (n := 1)).continuous.tendsto (mirror x)
  have hs : Tendsto swap (𝓝 (swap y)) (𝓝 y) := by
    simpa only [swap_swap] using (swap_smooth (n := 1)).continuous.tendsto (swap y)
  have h' : ContDiffAt ℝ ω g (mirror (mirror x)) := by rw [mirror_mirror]; exact hg.contDiffAt
  refine ⟨fun z => swap (g (mirror z)),
    (swap_smooth.contDiffAt.comp (f := fun z => g (mirror z)) (mirror x)
      (h'.comp (f := mirror) _ mirror_smooth.contDiffAt)).analyticAt,by simp [he],?_,?_⟩
  · filter_upwards [hm.eventually hr] with z hz
    simpa only [mirror_mirror] using hz.flip
  have ht := (hm.comp (continuous_fst.tendsto (mirror x,swap y))).prodMk_nhds
    (hs.comp (continuous_snd.tendsto (mirror x,swap y)))
  filter_upwards [ht.eventually hl] with z hz hv
  exact (congrArg swap (hz hv.flip)).trans (swap_swap _)

end CrossZero.Cusp
