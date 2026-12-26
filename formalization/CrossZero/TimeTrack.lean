module

public import CrossZero.FiniteFlow
public import CrossZero.GraphRegular

@[expose] public section

/-! A canonical finite-time trajectory, defined whenever a solution on
the stated interval has been proved to exist. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace CrossZero.Fiber
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {f g : ℝ → E} {x : E} {r T : ℝ}

structure Runs (X : E → E) (T : ℝ) (x : E) (f : ℝ → E) : Prop where
  start : f 0 = x
  ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (X (f t)) (Icc 0 T) t

def track (X : E → E) (T : ℝ) (x : E) : ℝ → E :=
  Classical.epsilon (Runs X T x)

lemma runs_track (h : ∃ f, Runs X T x f) : Runs X T x (track X T x) :=
  Classical.epsilon_spec h

lemma Runs.cont (h : Runs X T x f) : ContinuousOn f (Icc 0 T) :=
  fun t ht => (h.ode t ht).continuousWithinAt

lemma Runs.right (h : Runs X T x f) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt f (X (f t)) (Ici t) t :=
  (h.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

def Global (X : E → E) : Prop := ∃ K : ℝ≥0, LipschitzWith K X

lemma Runs.unique (h : Runs X T x f) (k : Runs X T x g) (hl : Global X) :
    EqOn f g (Icc 0 T) := by
  obtain ⟨K,hK⟩ := hl
  exact ODE_solution_unique (v := fun _ => X) (fun _ => hK) h.cont
    (fun _ ht => h.right ht) k.cont (fun _ ht => k.right ht) (h.start.trans k.start.symm)

lemma Runs.eq_track (h : Runs X T x f) (hl : Global X) {t} (ht : t ∈ Icc 0 T) :
    track X T x t = f t :=
  (runs_track ⟨f,h⟩).unique h hl ht

lemma Runs.shift (h : Runs X T x f) {s : ℝ} (hs : 0 ≤ s) (hr : s+r ≤ T) :
    Runs X r (f s) (fun t => f (s+t)) := by
  refine ⟨by simp, fun t ht => ?_⟩
  have hm : MapsTo (fun t => s+t) (Icc (0:ℝ) r) (Icc (0:ℝ) T) :=
    fun y hy => ⟨add_nonneg hs hy.1,(add_le_add_right hy.2 s).trans hr⟩
  have hd := (h.ode _ (hm ht)).scomp t ((hasDerivAt_id' t).const_add s).hasDerivWithinAt hm
  simpa [Function.comp_def] using hd

lemma Runs.restrict (h : Runs X T x f) (hr : r ≤ T) : Runs X r x f :=
  ⟨h.start, fun t ht => (h.ode t (Icc_subset_Icc_right hr ht)).mono (Icc_subset_Icc_right hr)⟩

lemma track_shift (hl : Global X) (hf : ∀ x, Runs X T x (track X T x))
    (x : E) {s : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (ht : s+r ≤ T) :
    track X T (track X T x s) r = track X T x (s+r) :=
  ((hf _).restrict (show r ≤ T by linarith)).unique ((hf x).shift hs ht) hl (right_mem_Icc.mpr hr)

variable [CompleteSpace E] {W : ℝ × E → E} {n : ℕ} {p : ℝ × E}
def fieldAt (W : ℝ × E → E) (a : ℝ) (x : E) := W (a,x)

lemma local_track (hw : ContDiff ℝ (n+1 : ℕ) W) (hl : ∀ a, Global (fieldAt W a))
    (hT : 0 ≤ T) (h : Runs (fieldAt W p.1) T p.2 f) :
    (∀ᶠ q : ℝ × E in 𝓝 p, Runs (fieldAt W q.1) T q.2 (track (fieldAt W q.1) T q.2)) ∧
    ∀ t ∈ Icc 0 T, ContDiffAt ℝ (n+1 : ℕ)
      (fun q : ℝ × E => track (fieldAt W q.1) T q.2 t) p := by
  obtain ⟨S⟩ := exists_finiteSolution (lam₀ := p.1) (a := 0) le_rfl hT
    isOpen_univ hw.contDiffOn (fun _ _ => mem_univ _) h.start h.ode
  let g (q : ℝ × E) (t : ℝ) := S.solMap q (clampIcc 0 T hT t)
  have he : ∀ᶠ q in 𝓝 p, Runs (fieldAt W q.1) T q.2 (g q) := by
    filter_upwards [S.solMap_zero,S.solMap_derivWithin] with q hq hd
    refine ⟨?_,fun t ht => ?_⟩
    · have he : clampIcc 0 T hT 0 = ⟨0,le_rfl,hT⟩ := Subtype.ext
        (clampIcc_of_mem hT (left_mem_Icc.mpr hT))
      exact (congrArg (S.solMap q) he).trans (hq le_rfl hT)
    · have he : clampIcc 0 T hT t = ⟨t,ht⟩ := Subtype.ext (clampIcc_of_mem hT ht)
      change HasDerivWithinAt (g q) (W (q.1, S.solMap q (clampIcc 0 T hT t))) _ _
      rw [he]
      exact hd hT ⟨t,ht⟩
  refine ⟨he.mono fun q hq => runs_track ⟨_,hq⟩, fun t ht => ?_⟩
  have hcd : ContDiffAt ℝ (n+1 : ℕ) (fun q => g q t) p :=
    (ContinuousMap.evalCLM ℝ (M := E) (clampIcc 0 T hT t)).contDiff.contDiffAt.comp p
      S.contDiff_solMap
  exact hcd.congr_of_eventuallyEq (he.mono fun q hq => hq.eq_track (hl q.1) ht)

end CrossZero.Fiber
