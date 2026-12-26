module

public import CrossZero.CornerWide

@[expose] public section

/-! Small positive normal levels, chosen independently of w.
The whole left horizontal projection is valid on the centre line. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}

def axis (b : Chart K (n+1)) (c r : ℝ) := r*Real.exp (b.tau (edge c r))

lemma axis_c (b : Chart K (n+1)) (c : ℝ) : ContDiff ℝ 1 (axis b c) :=
  contDiff_id.mul (((b.tau_c.of_le (by simp)).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).exp)

lemma axis_pos (b : Chart K (n+1)) (c : ℝ) : 0 < deriv (axis b c) 0 := by
  have ht : DifferentiableAt ℝ (fun r => Real.exp (b.tau (edge c r))) 0 :=
    ((b.tau_c.differentiable (by simp)).differentiableAt.comp _ (f := edge c)
      (by unfold edge;fun_prop)).exp
  have he := ((hasDerivAt_id' (0:ℝ)).mul ht.hasDerivAt).deriv
  exact he.trans_gt (by simpa using Real.exp_pos (b.tau (edge c 0)))


lemma at_edge (b : Chart (outer M) (n+1)) (hM : 1 ≤ M) (hp : ‖origin‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), Valid b c 0 := by
  have hi : atFoot (origin,0) ∈ interior (outer M) := by
    apply Horizontal.inner
    rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
    refine max_le hp.le (max_le ?_ ?_)
    · simpa [atFoot] using (show 0 ≤ M by linarith)
    · simpa [atFoot] using hM
  have ht : Tendsto (fun c : ℝ => edge c 0) (𝓝[>] 0) (𝓝 (edge 0 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  exact ht.eventually (eventually_eventually_nhds.mpr (b.valid_at hi))

structure Cut (r : Frame c) (b : Chart K (n+1)) (κ u v : ℝ) : Prop where
  pos : 0 < u
  run_pos : 0 < run r κ u
  valid : Valid b c u
  extent : ∀ᶠ x in 𝓝 (origin,(0:ℝ),u), Wide b c x
  level : axis b c u = v
  slope : 0 < deriv (axis b c) u

lemma cuts (r : Frame c) (κ : ℝ) (h : Valid b c 0) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ u, Cut r b κ u v := by
  let f := axis b c
  have hc := axis_c b c
  have hd := axis_pos b c
  have hi : ContDiffAt ℝ 1 (fun y : Plane => f y.2-y.1) (0,0) :=
    (hc.contDiffAt.comp _ (f := Prod.snd) contDiffAt_snd).sub contDiffAt_fst
  obtain ⟨u,hu,hs,he,_⟩ := implicit_finite (n := 1) le_rfl hi (by simp [f,axis])
    ((hc.differentiable (by simp) 0).hasDerivAt.sub_const 0) hd.ne'
  have ht : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hu] using
      (hs.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))),?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv hv'
    have hf : f (u v) = v := sub_eq_zero.mp hv
    exact pos_of_mul_pos_left (show 0 < f (u v) from hf.symm ▸ hv') (Real.exp_pos _).le
  have ht₀ := ht.mono_right nhdsWithin_le_nhds
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), Valid b c t :=
    (show ContinuousAt (edge c) 0 from
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually
        (eventually_eventually_nhds.mpr h)
  have hb : Tendsto (fun v => (origin,(0:ℝ),u v)) (𝓝[>] 0) (𝓝 zeroX) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ht₀)
  filter_upwards [ht.eventually self_mem_nhdsWithin,ht.eventually (Start.run_pos r κ),
    ht₀.eventually ha,hb.eventually (eventually_eventually_nhds.mpr (wide h)),
    he.filter_mono nhdsWithin_le_nhds,ht₀.eventually
      ((hc.continuous_deriv le_rfl).continuousAt.eventually (lt_mem_nhds hd))]
    with v hp hv he' hb' h₀ hu'
  exact ⟨_,hp,hv,he',hb',sub_eq_zero.mp h₀,hu'⟩

end Left
end CrossZero.UpperArc.Corner
