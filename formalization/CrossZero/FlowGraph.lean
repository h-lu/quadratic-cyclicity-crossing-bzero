module

public import CrossZero.TrackDefect

@[expose] public section

/-! A smooth graph tangent to the original autonomous vector field.
The proof uses a commuting pair of time intervals, so invariance is
proved for the continuous flow as well as the chosen discrete time. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a R T ε : ℝ} {b : Base E} {W : ℝ × E × F → E × F}
  {Y : E × F → E × F} {u : E → F}

def Tangent (Y : E × F → E × F) (u : E → F) (x : E) : Prop :=
  fderiv ℝ u x (Y (x,u x)).1 = (Y (x,u x)).2

lemma runs_tangent {x : E} {f : ℝ → E × F}
    (h : Runs Y 1 (x,u x) f) (hu : Differentiable ℝ u)
    (he : ∀ t ∈ Icc (0:ℝ) 1, (f t).2 = u (f t).1) : Tangent Y u x := by
  have hz := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hd := h.ode 0 hz
  have h₁ : HasDerivWithinAt (fun t => (f t).1) (Y (f 0)).1 (Icc 0 1) 0 :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have h₂ : HasDerivWithinAt (fun t => (f t).2) (Y (f 0)).2 (Icc 0 1) 0 :=
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have hh : HasDerivWithinAt (fun t => (f t).2) (fderiv ℝ u (f 0).1 (Y (f 0)).1) (Icc 0 1) 0 :=
    ((hu _).hasFDerivAt.comp_hasDerivWithinAt 0 h₁).congr he (he _ hz)
  have hq := (hh.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hz)).symm.trans
    (h₂.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hz))
  rw [h.start] at hq
  exact hq

lemma TimeStep.capture (s : TimeStep Y T n) (ht : 0 < T)
    (he : Fixed Y T u) (hl : Lip 1 u) (hu : ∀ x, ‖u x‖ ≤ ε)
    (hY : Global Y) {f : ℝ → E × F}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (Y (f t)) (Ici 0) t)
    {M : ℝ} (hM : ∀ t ≥ 0, ‖(f t).2‖ ≤ M) : (f 0).2 = u (f 0).1 := by
  let D (j : ℕ) := departure u (f (j*T))
  have hc (j : ℕ) : track Y (T+1) (f (j*T)) T = f ((↑(j+1:ℕ))*T) := by
    have hh : Runs Y (j*T+(T+1)) (f 0) f :=
      ⟨rfl,fun t h => (hf t h.1).mono Icc_subset_Ici_self⟩
    have hg := (hh.shift (show 0 ≤ (j:ℝ)*T by positivity) (le_refl _)).eq_track hY
      (show T ∈ Icc (0:ℝ) (T+1) from ⟨ht.le,by linarith⟩)
    simpa [add_mul] using hg
  have hr (j : ℕ) : D j ≤ (2*Real.exp (-T)) * D (j+1) := by
    have hh := s.departure_step he hl (f (j*T))
    rw [hc j] at hh
    exact hh
  have hb (j : ℕ) : D j ≤ M+ε :=
    (norm_sub_le _ _).trans (add_le_add (hM _ (by positivity)) (hu _))
  have hh := vanish (g := Nat.succ) (mul_nonneg (by norm_num) s.scale)
    (by linarith [s.small]) hb hr 0
  simpa [D,departure,sub_eq_zero] using hh

structure Graph (Y : E × F → E × F) (u : E → F) (n : ℕ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ (n+1 : ℕ) u
  lip : Lip 1 u
  bound : ∀ x, ‖u x‖ ≤ ε
  tangent : ∀ x, Tangent Y u x
  capture : ∀ (f : ℝ → E × F) (M : ℝ), (∀ t ≥ 0, HasDerivWithinAt f (Y (f t)) (Ici 0) t) →
    (∀ t ≥ 0, ‖(f t).2‖ ≤ M) → (f 0).2 = u (f 0).1

lemma Graph.equilibrium (g : Graph Y u n ε) {z : E × F} (h : Y z = 0) :
    u z.1 = z.2 := by
  refine (g.capture (fun _ => z) ‖z.2‖ (fun t _ => ?_) (fun _ _ => le_rfl)).symm
  rw [h]
  exact (hasDerivAt_const t z).hasDerivWithinAt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Family.graph (h : Family b W n R) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∃ u, Graph (fieldAt W a) u n ε := by
  obtain ⟨T,ht,hg⟩ := choose_time n
  filter_upwards [h.step ht hg (half_pos hε)] with a ha
  obtain ⟨s,hv,hf⟩ := ha
  obtain ⟨u,hl,hb,he⟩ := s.exists_graph
  have hu : ∀ x, ‖u x‖ ≤ ε := by
    simpa [mul_div_cancel₀,← mul_div_assoc] using TimeStep.bound s he hb (half_pos hε).le hv
  have hd := s.regular hl he
  refine ⟨u,hd,hl,hu,fun x => ?_,fun _ _ hg hM =>
    TimeStep.capture s ht he hl hu (h.global a) hg hM⟩
  refine runs_tangent ((hf _).restrict (by linarith)) (hd.differentiable (by simp)) ?_
  intro t ht'
  obtain ⟨M,hM⟩ := h.short_bound ht hf ht' hu
  let Z (x : E) := track (fieldAt W a) (T+1) (x,u x) t
  let g := along (baseMap (fieldAt W a) T) u
  refine TimeStep.on_graph s (Z := Z) (g := g) (M := M+ε) he hl
    (fun y => (norm_sub_le _ _).trans (add_le_add (hM y) (hu _))) ?_ x
  intro y
  dsimp only [Z]
  rw [track_shift (h.global a) hf _ ht'.1 ht.le (by linarith [ht'.2]),add_comm t T,
    ← track_shift (h.global a) hf _ ht.le ht'.1 (by linarith [ht'.2]),
    TimeStep.forward he y]

end CrossZero.Fiber
