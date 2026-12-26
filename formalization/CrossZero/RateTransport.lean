module

public import CrossZero.MovingRates

@[expose] public section

/-! Simultaneous transport equations for the phase and the normal
factor, on the blown-up coordinate w = a t. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ} {K : Set E} {R : P × E × ℝ → ℝ × ℝ}
  {Z : E → E} {φ : E × ℝ → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma quotient_mul (R : P × E × ℝ → ℝ × ℝ) (φ : E × ℝ → E) (q : Args P E × ℝ)
    (h : φ (q.1.2.1,0) = q.1.2.1) : q.2 • quotient R φ q = jump R φ q := by
  have hz : jump R φ (q.1,0) = 0 := by simp [jump,raw,moved,h]
  refine Prod.ext ?_ ?_
  · exact (divide_mul (fun r => (jump R φ r).1) q).trans (by rw [hz]; simp)
  · exact (divide_mul (fun r => (jump R φ r).2) q).trans (by rw [hz]; simp)

namespace Rates
variable (h : Rates R Z φ K (n+2)) {y : E} {m t : ℝ}
include h

lemma quotient_zero (hy : y ∈ K) (hg : Good R φ (n+2) y (t*m)) :
    quotient R φ (((0:P × ℝ),y,m),t) = 0 := by
  have ht : Tendsto (fun s : ℝ => (s*m,y)) (𝓝 0) (𝓝 (0,y)) := by
    simpa using ((continuousAt_id.mul continuousAt_const).prodMk
      (continuousAt_const (y := y)) : ContinuousAt (fun s : ℝ => (s*m,y)) 0).tendsto
  have hz : ∀ᶠ s in 𝓝 (0:ℝ), jump R φ (((0:P × ℝ),y,m),s) = 0 :=
    (ht.eventually (h.good_near hy)).mono fun s hs => h.jump_zero hy hs
  have hh := h.jump_zero hy hg
  exact Prod.ext (divide_zero (f := fun q => (jump R φ q).1)
    (hz.mono fun _ h => congrArg Prod.fst h) (congrArg Prod.fst hh))
    (divide_zero (f := fun q => (jump R φ q).2)
      (hz.mono fun _ h => congrArg Prod.snd h) (congrArg Prod.snd hh))

lemma transport_zero {v : ℝ × ℝ} (hy : y ∈ K) (hg : Good R φ (n+2) y (t*v.1)) :
    transport R Z φ (0,(y,t),v) = ((damp E).D (y,t),v) := by
  have hh := h.quotient_zero hy hg
  simp [transport,pack,raw,(h.limit _ hy).self_of_nhds,hh,damp]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

lemma quotient_smooth (hy : y ∈ K) (hg : Good R φ (n+2) y (t*m)) :
    ContDiffAt ℝ (n+1:ℕ) (quotient R φ) (((0:P × ℝ),y,m),t) := by
  have h0 := h.jump_smooth (m := m) (t := 0) hy (by rw [zero_mul]; exact h.good_zero hy)
  have ht := h.jump_smooth hy hg
  exact (divide_smooth ht.fst h0.fst).prodMk (divide_smooth ht.snd h0.snd)

lemma transport_smooth {v : ℝ × ℝ} (hy : y ∈ K) (hg : Good R φ (n+2) y (t*v.1)) :
    ContDiffAt ℝ (n+1:ℕ) (transport R Z φ) (0,(y,t),v) := by
  let q : Lift P E := (0,(y,t),v)
  have hh := (h.quotient_smooth hy hg).comp (f := pack) q (by unfold pack; fun_prop)
  have hle : ((n+1:ℕ) : ℕ∞ω) ≤ ↑(n+2:ℕ) := by exact_mod_cast Nat.le_succ (n+1)
  have hr : ContDiffAt ℝ (n+1:ℕ) R (raw (pack q)) := by
    simpa [raw,pack,q] using (h.speed y hy).of_le hle
  have hr' := hr.comp (f := fun z : Lift P E => raw (pack z)) q (by unfold raw pack; fun_prop)
  have hd := ((h.direction y hy).of_le hle).comp (f := fun z : Lift P E => z.2.1.1) q
    (by fun_prop)
  exact ((hr'.fst.smul hd).prodMk (hr'.snd.neg.mul contDiffAt_snd.fst.snd)).prodMk
    ((hr'.snd.smul contDiffAt_snd.snd).add hh)

theorem solve (hk : IsCompact K) :
    ∃ ε > 0, ∃ u, Section (transport R Z φ) (K ×ˢ closedBall (0:ℝ) 1) (n+1) ε u := by
  obtain ⟨ε,hε,hg⟩ := h.good_box hk
  refine ⟨ε,hε,param_graph (damp E) (hk.prod (isCompact_closedBall _ _)) hε ?_ ?_⟩
  · intro x hx v hv
    exact h.transport_smooth hx.1 (hg _ hx.1 _ _ (mem_closedBall_zero_iff.mp hx.2)
      ((norm_fst_le v).trans hv))
  · intro x hx v hv
    exact h.transport_zero hx.1 (hg _ hx.1 _ _ (mem_closedBall_zero_iff.mp hx.2)
      ((norm_fst_le v).trans hv))

end Rates
end CrossZero.Fiber
