module

public import CrossZero.CriticalOrientation
public import CrossZero.FixedUpper

@[expose] public section

/-! Localizing all high critical points of q in a thin spherical tube
of a finite chain. No prior two-sided Hausdorff estimate is needed. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero.Saddle
open Power.Negative

def planeView (u : PoincareDisc) : Plane := (u.val 0/u.val 2,u.val 1/u.val 2)

@[simp] lemma planeView_embed (z : Plane) : planeView (poincareEmbed z) = z := by
  have hr : Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  ext <;> simp only [planeView,poincareEmbed,vec3_0,vec3_1,vec3_2] <;> field_simp

lemma planeView_cont {u : PoincareDisc} (h : 0 < u.val 2) : ContinuousAt planeView u := by
  have hc (i) : Continuous (fun w : PoincareDisc => w.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp PoincareDisc.continuous_val
  exact ((hc 0).continuousAt.div (hc 2).continuousAt h.ne').prodMk
    ((hc 1).continuousAt.div (hc 2).continuousAt h.ne')

variable {d ε : ℝ} {u : PoincareDisc}

lemma chain_turn (hu : u ∈ chain (d/2)) :
    0 < u.val 2 ∧ (256 ≤ q (planeView u) → speed 0 (planeView u) = 0 →
      q (planeView u) = top d) := by
  rcases hu with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · exact ⟨poincareEmbed_val_2_pos _,by simp [q]⟩
  refine ⟨poincareEmbed_val_2_pos _,?_⟩
  rw [planeView_embed]
  intro hq he
  have hpos : 0 < q (x,(1 + 2*(d/2)) * (1 - d/2*x^2) / (2*(d/2)) - 1) := by linarith
  rw [speed,add_zero] at he
  have h0 : x = 0 := (mul_eq_zero.mp he).resolve_right hpos.ne'
  subst x
  simp only [q,top]
  ring

lemma turn_near (hu : u ∈ chain (d/2)) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (((0:ℝ),(0:ℝ)),u), 256 ≤ q (planeView z.2) →
      speed z.1.1 (planeView z.2) = 0 → dist (q (planeView z.2)) (top d) < ε := by
  let z₀ := (((0:ℝ),(0:ℝ)),u)
  have hc : ContinuousAt (fun z : (ℝ × ℝ) × PoincareDisc => planeView z.2) z₀ :=
    ContinuousAt.comp (f := @Prod.snd (ℝ × ℝ) PoincareDisc) (g := planeView)
      (x := z₀) (planeView_cont (chain_turn hu).1) continuousAt_snd
  have hq := continuous_q.continuousAt.comp hc
  have hs : ContinuousAt (fun z : (ℝ × ℝ) × PoincareDisc => speed z.1.1 (planeView z.2)) z₀ :=
    (hc.fst.mul hq).add continuousAt_fst.fst
  by_cases h : 256 ≤ q (planeView u)
  · by_cases hv : speed 0 (planeView u) = 0
    · have ht : Tendsto (fun z : (ℝ × ℝ) × PoincareDisc => q (planeView z.2)) (𝓝 z₀)
          (𝓝 (top d)) := by rw [← (chain_turn hu).2 h hv]; exact hq
      filter_upwards [ht.eventually (ball_mem_nhds _ hε)] with z hz _ _
      exact hz
    filter_upwards [hs.tendsto.eventually_ne hv] with z hz _ he
    exact (hz he).elim
  filter_upwards [hq.tendsto.eventually_lt_const (not_le.mp h)] with z hz he
  exact (hz.not_ge he).elim

theorem localize_turn (d : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 (ref d), ∀ Q : ℝ, 256 < Q →
      infDist (poincareEmbed (upperTurn p.δ Q)) (chain (d/2)) < ρ → dist Q (top d) < ε := by
  have h : ∀ᶠ t in 𝓝 ((0:ℝ),(0:ℝ)), ∀ w ∈ (univ : Set PoincareDisc),
      infDist w (chain (d/2)) < t.2 → 256 ≤ q (planeView w) →
      speed t.1 (planeView w) = 0 → dist (q (planeView w)) (top d) < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro w _
    by_cases hw : w ∈ chain (d/2)
    · exact (turn_near hw hε).mono fun _ he _ => he
    have hp := ((chain_compact _).isClosed.notMem_iff_infDist_pos (chain_nonempty _)).mp hw
    have ht : ContinuousAt (fun z : (ℝ × ℝ) × PoincareDisc => infDist z.2 (chain (d/2)))
        (((0:ℝ),(0:ℝ)),w) := (continuous_infDist_pt _).continuousAt.comp continuousAt_snd
    filter_upwards [continuousAt_fst.snd.eventually_lt ht hp] with z hz he
    exact (hz.not_ge he.le).elim
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,half_pos hr,?_⟩
  have hδ : ContinuousAt Params.δ (ref d) := by unfold Params.δ; fun_prop
  filter_upwards [hδ.eventually (ball_mem_nhds _ hr)] with p hp Q hQ hm
  have hdist : dist (p.δ,r/2) ((0:ℝ),(0:ℝ)) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hp,by simp [abs_of_pos hr,half_lt_self hr]⟩
  have hh := he hdist _ (mem_univ _) hm
  rw [planeView_embed,q_upperTurn] at hh
  exact hh hQ.le (speed_upperTurn _ (by linarith))

end CrossZero.Saddle
