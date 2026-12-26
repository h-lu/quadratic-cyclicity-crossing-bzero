module

public import CrossZero.PathOuter

@[expose] public section

/-! Jointly smooth true bottom return, with both the field and the
entry point allowed to vary. Invert the backwards first-arrival
height and concatenate the two segments at the common turn. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
variable {p : Params} {Q : ℝ}

structure Section (p : Params) (Q : ℝ) where
  D : Params × ℝ → ℝ
  τ : Params × ℝ → ℝ
  smooth : ContDiffAt ℝ (⊤ : ℕ∞) D (p,p.FR Q)
  time : ContDiffAt ℝ (⊤ : ℕ∞) τ (p,p.FR Q)
  identity : ∀ᶠ y : Params × ℝ in 𝓝 (p,Q), D (y.1,y.1.FR y.2) = y.1.f y.2
  first : ∀ᶠ y in 𝓝 (p,p.FR Q), Bottom (bottomPt y.2) ∧
    FirstHit y.1.field (bottomPt y.2) Bottom (τ y) (bottomPt (y.2+D y))

theorem section_exists (h : p.openTurn Q) (hQ : 1/2 < Q) : Nonempty (Section p Q) := by
  let F (x : (Params × ℝ) × ℝ) := x.1.1.FR x.2-x.1.2
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) F ((p,p.FR Q),Q) :=
    (h.2.2.arrival_smooth.comp ((p,p.FR Q),Q) (f := fun x : (Params × ℝ) × ℝ => (x.1.1,x.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hd : HasDerivAt (fun t => F ((p,p.FR Q),t)) (deriv p.FR Q) Q :=
    (h.2.2.smooth_at.1.differentiableAt (by simp)).hasDerivAt.sub_const (p.FR Q)
  obtain ⟨u,hu,hc,he,hv⟩ := implicit_time hs (sub_self _) hd h.slopes.2.ne
  let z (x : Params × ℝ) := (x.1,u x)
  have hz : z (p,p.FR Q) = (p,Q) := Prod.ext rfl hu
  have hm : ContDiffAt ℝ (⊤ : ℕ∞) z (p,p.FR Q) := contDiffAt_fst.prodMk hc
  have ht : Tendsto z (𝓝 (p,p.FR Q)) (𝓝 (p,Q)) := hz ▸ hm.continuousAt.tendsto
  have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Params × ℝ => y.1.roundTime y.2) (p,Q) :=
    h.2.2.smooth.1.fst.add h.2.1.smooth.1.fst
  have hf := h.f_joint_smooth
  rw [← hz] at hf hh
  refine ⟨⟨fun x => x.1.f (u x),fun x => x.1.roundTime (u x),
    hf.comp _ (f := z) hm,hh.comp _ (f := z) hm,?_,?_⟩⟩
  · have hi : ContinuousAt (fun y : Params × ℝ => ((y.1,y.1.FR y.2),y.2)) (p,Q) :=
      (continuousAt_fst.prodMk h.2.2.arrival_smooth.continuousAt).prodMk continuousAt_snd
    filter_upwards [hi.eventually hv] with y hy
    rw [hy.mp (sub_self _)]
  filter_upwards [he,ht.eventually h.eventually_joint,
    ht.snd_nhds.eventually (lt_mem_nhds hQ)] with x hx ho hq
  have hr : x.1.FR (u x) = x.2 := sub_eq_zero.mp hx
  have h₀ : Bottom (bottomPt (x.1.FR (u x))) := ho.passes.hits.2.2.1
  have h₁ : FirstHit x.1.field (bottomPt (x.1.FR (u x))) Bottom
      (x.1.roundTime (u x)) (bottomPt (x.1.FL (u x))) := ho.passes.bottom_return hq.le
  rw [hr] at h₀ h₁
  refine ⟨h₀,?_⟩
  rw [Params.f,hr,add_sub_cancel]
  exact h₁

end CrossZero.Transition
