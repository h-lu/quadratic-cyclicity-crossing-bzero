module

public import CrossZero.BottomReturn

@[expose] public section

/-! Comparison of the true return with the two arrivals. The parameter
of the straight section is the change in bottom height. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {X : QuadField} {Γ : Orbit} {z w n : Plane} {T δ h : ℝ} {P τ : ℝ → ℝ}

lemma Segment.mem_of_start {γ : ℝ → Plane} (hd : Segment X γ T)
    (hΓ : IsPeriodicOrbit X Γ) (hz : γ 0 ∈ Γ) {t : ℝ} (ht : t ∈ Icc 0 T) : γ t ∈ Γ := by
  obtain ⟨η,U,he,hη⟩ := exists_isMinimalPeriodParam hΓ _ hz
  have hη' : Segment X η T := fun t _ => hη.2.1 t
  rw [hd.unique hη' he.symm ht ht]
  exact hη.mem _

lemma FirstHit.mem_of_start {S : Plane → Prop} (h : FirstHit X z S T w)
    (hΓ : IsPeriodicOrbit X Γ) (hz : z ∈ Γ) : w ∈ Γ := by
  obtain ⟨hT,_,γ,hd,hz',hw,_⟩ := h
  rw [← hw]
  exact hd.mem_of_start hΓ (hz'.symm ▸ hz) (right_mem_Icc.mpr hT.le)

namespace IsFirstReturnMap

lemma radius (h : IsFirstReturnMap X Γ z n T P τ δ) : 0 < δ := h.2.2.2.1

lemma zero (h : IsFirstReturnMap X Γ z n T P τ δ) : P 0 = 0 := h.2.2.2.2.2.2.1

lemma smooth (h : IsFirstReturnMap X Γ z n T P τ δ) : ContDiffAt ℝ (⊤ : ℕ∞) P 0 :=
  h.2.2.2.2.1.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr h.radius) h.radius)

lemma compare_bottom (hr : IsFirstReturnMap X Γ (bottomPt h) vertical T P τ δ)
    {r l t : ℝ} (h₀ : r-h ∈ Ioo (-δ) δ) (h₁ : l-h ∈ Ioo (-δ) δ)
    (hp : h + P (r-h) < 1/2) (h₂ : P (r-h) ∈ Ioo (-δ) δ)
    (hf : FirstHit X (bottomPt r) Bottom t (bottomPt l)) :
    P (r-h) = l-h ∧ τ (r-h) = t := by
  let S := fun v => v ∈ (fun u => bottomPt h + u • vertical) '' Ioo (-δ) δ
  obtain ⟨γ,hd,hz,hw,ht,hn⟩ := hr.2.2.2.2.2.2.2.2 _ h₀
  rw [bottomPt_add,add_sub_cancel] at hz
  rw [bottomPt_add] at hw
  have hmem : S (γ (τ (r-h))) := ⟨_,h₂,by simp only [bottomPt_add,hw]⟩
  have hhit : FirstHit X (bottomPt r) S (τ (r-h)) (γ (τ (r-h))) :=
    ⟨ht,hmem,γ,hd,hz,rfl,hn⟩
  have hl : S (bottomPt l) := ⟨_,h₁,by simp only [bottomPt_add,add_sub_cancel]⟩
  have hb : Bottom (γ (τ (r-h))) := by
    rw [hw]
    exact ⟨rfl,by rwa [q_bottomPt]⟩
  obtain ⟨he,he'⟩ := hhit.compare hf hb hl
  rw [hw] at he'
  have hh := congrArg q he'
  rw [q_bottomPt,q_bottomPt] at hh
  exact ⟨by linarith,he⟩

end IsFirstReturnMap

namespace Params

variable {p : Params} {Q : ℝ}

lemma openTurn.bottom_map (h : p.openTurn Q) (hΓ : IsPeriodicOrbit p.field Γ)
    (he : Qmax Γ = Q) :
    ∃ T P τ δ, IsFirstReturnMap p.field Γ (bottomPt (p.FL Q)) vertical T P τ δ := by
  have hz := h.passes.hits.1.mem_of_start hΓ (hΓ.upper_mem he)
  obtain ⟨γ,T,hγ,hmin⟩ := exists_isMinimalPeriodParam hΓ _ hz
  have hv := h.2.1.2.2.2
  rw [h.2.1.endpoint] at hv
  refine ⟨T,exists_isFirstReturnMap hγ hmin ?_⟩
  simpa [det2_apply,vertical,bottomPt,FL] using hv.ne'

theorem openTurn.return_identity (h : p.openTurn Q) (hQ : 1/2 < Q) (hf : p.f Q = 0)
    (hr : IsFirstReturnMap p.field Γ (bottomPt (p.FL Q)) vertical T P τ δ) :
    ∀ᶠ u in 𝓝 Q, P (p.FR u - p.FL Q) = p.FL u - p.FL Q ∧
      τ (p.FR u - p.FL Q) = p.roundTime u := by
  have he := sub_eq_zero.mp hf
  have hl : Tendsto (fun u => p.FL u - p.FL Q) (𝓝 Q) (𝓝 0) := by
    have ht : ContinuousAt p.FL Q := h.2.1.smooth_at.1.continuousAt
    simpa only [sub_self] using ht.tendsto.sub (tendsto_const_nhds (x := p.FL Q))
  have hv : Tendsto (fun u => p.FR u - p.FL Q) (𝓝 Q) (𝓝 0) := by
    have ht : ContinuousAt p.FR Q := h.2.2.smooth_at.1.continuousAt
    simpa only [he,sub_self] using ht.tendsto.sub (tendsto_const_nhds (x := p.FL Q))
  have hp : Tendsto (fun u => P (p.FR u - p.FL Q)) (𝓝 Q) (𝓝 0) := by
    simpa only [hr.zero,Function.comp_def] using hr.smooth.continuousAt.tendsto.comp hv
  have hδ := Ioo_mem_nhds (neg_lt_zero.mpr hr.radius) hr.radius
  have hb : p.FL Q < 1/2 := by
    have hb' : q (bottomPt (p.FL Q)) < 1/2 := h.passes.hits.1.2.1.2
    rwa [q_bottomPt] at hb'
  filter_upwards [h.nearby_bottom_return hQ,hv.eventually hδ,hl.eventually hδ,
    hp.eventually hδ,hp.eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with u hu h₀ h₁ h₂ h₃
  exact hr.compare_bottom h₀ h₁ (by linarith) h₂ hu

end Params
end CrossZero
