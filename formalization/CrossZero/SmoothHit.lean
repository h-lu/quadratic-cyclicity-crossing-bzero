module

public import CrossZero.Event

@[expose] public section

/-! Smooth dependence of the actual first arrival on the coefficients
and starting point. This statement is about the selected time and
endpoint, not just a solution of the hitting equation. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {X : QuadField} {z : Plane} {γ : ℝ → Plane} {T : ℝ}

theorem Segment.flow (hd : Segment X γ T) (hT : 0 < T) (hz : γ 0 = z) :
    ∃ a b : ℝ, a < 0 ∧ T < b ∧ ∃ u : ℝ → Plane, ∃ Φ : QuadFlow a b X z u,
      (∀ t ∈ Icc 0 T, u t = γ t) ∧ (∀ t ∈ Icc 0 T, Φ.flow (X,z) t = γ t) := by
  obtain ⟨ε,hε,u,hu,he⟩ := quadField_extend_Icc X hT.le hd
  have ha := neg_lt_zero.mpr hε
  have hb : T < T+ε := by linarith
  obtain ⟨Φ⟩ := exists_quadFlow ha (hT.trans hb) ((he 0 (left_mem_Icc.mpr hT.le)).trans hz) hu
  exact ⟨_,_,ha,hb,u,Φ,he,fun t ht =>
    (Φ.flow_self _ ⟨ha.le.trans ht.1,ht.2.trans hb.le⟩).trans (he _ ht)⟩

abbrev Initial := QuadField × Plane

def bottomHit (w : Initial) : ℝ × Plane := hit w.1 w.2 Bottom

lemma clear_hit_time (h : Clear X z) :
    ∃ γ, Segment X γ (bottomHit (X,z)).1 ∧ γ 0 = z ∧
      γ (bottomHit (X,z)).1 = (bottomHit (X,z)).2 ∧
      ∀ t ∈ Ico 0 (bottomHit (X,z)).1, ¬ClosedBottom (γ t) := by
  obtain ⟨T,hT,γ,hd,hz,hb,hn⟩ := h
  have he : FirstHit X z Bottom T (γ T) :=
    ⟨hT,hb,γ,hd,hz,rfl,fun t ht he' => hn t ⟨ht.1.le,ht.2⟩ ⟨he'.1,he'.2.le⟩⟩
  simp only [bottomHit,he.eq_hit]
  exact ⟨γ,hd,hz,rfl,hn⟩

/-- The transverse part of the domain of clear bottom shots is open;
the time and endpoint are jointly smooth there. -/
theorem Clear.smooth (h : Clear X z)
    (htr : (X.eval (bottomHit (X,z)).2).1 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) bottomHit (X,z) ∧
    ∀ᶠ w : Initial in 𝓝 (X,z), Clear w.1 w.2 := by
  let T := (bottomHit (X,z)).1
  obtain ⟨γ,hd,hz,he,hn⟩ := clear_hit_time h
  have hT : 0 < T := h.reaches.spec.1
  have hw : Bottom (γ T) := he.symm ▸ h.reaches.spec.2.1
  obtain ⟨a,b,ha,hb,u,Φ,_,hΦ⟩ := hd.flow hT hz
  let F : Initial × ℝ → Plane := fun v => Φ.flow v.1 v.2
  have hc (t) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ (⊤ : ℕ∞) F ((X,z),t) := by
    have hcd := Φ.flow_joint_contDiffAt t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
    exact hcd.comp ((X,z),t) (contDiffAt_snd.prodMk contDiffAt_fst)
  have ht := right_mem_Icc.mpr hT.le
  have hend : F ((X,z),T) = γ T := hΦ _ ht
  have hv : (X.eval (F ((X,z),T))).1 ≠ 0 := by rw [hend]; exact he.symm ▸ htr
  have hdF : HasDerivAt (fun t => (F ((X,z),t)).1) (X.eval (F ((X,z),T))).1 T :=
    deriv_x (Φ.flow_hasDerivAt.self_of_nhds T ⟨ha.trans hT,hb⟩)
  obtain ⟨τ,hτ,hcd,hi,hu⟩ := implicit_time (hc _ ht).fst (by rw [hend]; exact hw.1) hdF hv
  have hτp : 0 < τ (X,z) := hτ.symm ▸ hT
  have hτb : τ (X,z) < b := hτ.symm ▸ hb
  have hno : ∀ᶠ w : Initial in 𝓝 (X,z), ∀ t ∈ Ico 0 (τ w), ¬ClosedBottom (F (w,t)) := by
    apply eventually_no_earlier hcd.continuousAt hτp
    · rw [hτ]
      exact fun t ht' => (hc t ht').continuousAt
    · rw [hτ]
      intro t ht'
      change ¬ClosedBottom (Φ.flow (X,z) t)
      rw [hΦ _ ⟨ht'.1,ht'.2.le⟩]
      exact hn _ ht'
    · rwa [hτ]
  let G : Initial → Plane := fun w => F (w,τ w)
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) G (X,z) :=
    (hc (τ (X,z)) (by rwa [hτ])).comp (f := fun w : Initial => (w,τ w)) (X,z)
      (contDiffAt_id.prodMk hcd)
  have hb' : q (G (X,z)) < 1/2 := by
    unfold G
    rw [hτ,hend]
    exact hw.2
  have heq : ∀ᶠ w : Initial in 𝓝 (X,z), bottomHit w = (τ w,G w) ∧ Clear w.1 w.2 := by
    filter_upwards [hcd.continuousAt.eventually (Ioo_mem_nhds hτp hτb),hi,hno,
      (continuous_q.continuousAt.comp hg.continuousAt).eventually (gt_mem_nhds hb'),
      Φ.flow_zero,Φ.flow_hasDerivAt] with w htw hiw hnw hbw hzw hdw
    have hseg : Segment w.1 (Φ.flow w) (τ w) :=
      fun t ht' => hdw t ⟨ha.trans_le ht'.1,ht'.2.trans_lt htw.2⟩
    have hbot : Bottom (G w) := ⟨hiw,hbw⟩
    have hhit : FirstHit w.1 w.2 Bottom (τ w) (G w) :=
      ⟨htw.1,hbot,Φ.flow w,hseg,hzw,rfl,fun t ht' hb'' =>
        hnw t ⟨ht'.1.le,ht'.2⟩ ⟨hb''.1,hb''.2.le⟩⟩
    exact ⟨hhit.eq_hit,τ w,htw.1,Φ.flow w,hseg,hzw,hbot,hnw⟩
  exact ⟨(hcd.prodMk hg).congr_of_eventuallyEq (heq.mono fun _ e => e.1),
    heq.mono fun _ e => e.2⟩

end CrossZero
