module

public import CrossZero.LVIntegrals

@[expose] public section

/-! Every regular pair of shots on the centre locus already closes.
In particular we do not assume one returning orbit in order to
deduce the identity on the rest of a compact interval. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params.LV

variable {p : Params} {v Q σ T : ℝ} {γ : ℝ → Plane} {z : Plane}

lemma U_of_factor (h : locus p v) (hf : flat p v) (hq : 0 < q z)
    (hp : 0 < p.lvFactor v z) : U v (q z) ≠ 0 := by
  intro e
  have hv : v < 0 := neg_of_mul_neg_left (by unfold U at e; linarith : v*q z < 0) hq.le
  have hb : p.B < 0 := neg_of_mul_neg_left (h.2.1.trans_lt hv) (C_pos hf).le
  unfold U at e
  rw [lvFactor,e] at hp
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hq.le
    (mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _)))

lemma P_of_factor (hq : 0 < q z) (hU : U v (q z) ≠ 0)
    (hp : 0 < p.lvFactor v z) : 0 < P p (R v z) := by
  have he : p.lvFactor v z = q z * U v (q z)^2 * P p (R v z) := by
    unfold P R
    field_simp
    unfold lvFactor U
    ring
  rw [he] at hp
  exact pos_of_mul_pos_right hp (mul_nonneg hq.le (sq_nonneg _))

lemma domain (h : locus p v) (hf : flat p v) (hδ : p.δ = 0)
    (hr : p.regular Q) (hQ : 4 ≤ Q)
    (hd : Segment (σ • p.field) γ T) (hz : γ 0 = upperTurn p.δ Q) :
    ∀ t ∈ Icc 0 T, 0 < q (γ t) ∧ 0 < U v (q (γ t)) ∧
      ∀ r ∈ uIcc 0 (R v (γ t)), 0 < P p r := by
  have hq₀ : q (γ 0) = Q := by rw [hz,q_upperTurn]
  have hu₀ : 0 < U v (q (γ 0)) := by
    rw [hq₀]
    have he : p.Gq Q = U v Q * A v Q := by simp only [Gq,G,hδ,h.1,A,U]; ring
    have hneg : A v Q < 0 := by unfold A; nlinarith [(abs_le.mp hf.1).1]
    exact pos_of_mul_neg_left (he.symm.trans_lt hr.2) hneg.le
  have hfac := lvFactor_spec h.1 h.2.1 h.2.2 hδ
  have hp₀ : 0 < p.lvFactor v (γ 0) := by rw [hz]; exact lvFactor_pos h.1 hδ hr
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < p.lvFactor v (γ t) := by
    rcases ht.1.eq_or_lt with e|h'
    · rwa [← e]
    rw [hfac.transport h' (show Segment (σ • p.field) γ t from
      fun s hs => hd _ ⟨hs.1,hs.2.trans ht.2⟩)]
    exact mul_pos (Real.exp_pos _) hp₀
  have hc := continuous_q.comp_continuousOn hd.continuousOn
  have hq (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < q (γ t) := by
    by_contra! hn
    obtain ⟨r,hr',he⟩ := intermediate_value_Icc' ht.1
      (hc.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (q (γ t)) (q (γ 0)) from
        ⟨hn,hq₀.symm ▸ hr.1.le⟩)
    have hh := hp r ⟨hr'.1,hr'.2.trans ht.2⟩
    change q (γ r) = 0 at he
    rw [lvFactor,he,zero_mul] at hh
    exact lt_irrefl _ hh
  have huc := (show Continuous (U v) by unfold U; fun_prop).comp_continuousOn hc
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < U v (q (γ t)) := by
    by_contra! hn
    obtain ⟨r,hr',he⟩ := intermediate_value_Icc' ht.1
      (huc.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (U v (q (γ t))) (U v (q (γ 0))) from
        ⟨hn,hu₀.le⟩)
    have hm : r ∈ Icc 0 T := ⟨hr'.1,hr'.2.trans ht.2⟩
    exact U_of_factor h hf (hq r hm) (hp r hm) he
  have hrc : ContinuousOn (R v ∘ γ) (Icc 0 T) :=
    hd.continuousOn.fst.div huc fun t ht => (hu _ ht).ne'
  have hR₀ : (R v ∘ γ) 0 = 0 := by simp [R,hz,upperTurn,hδ]
  intro t ht
  refine ⟨hq _ ht,hu _ ht,fun r hr' => ?_⟩
  rw [← hR₀] at hr'
  have hm : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  obtain ⟨w,hw,rfl⟩ := intermediate_value_uIcc (hrc.mono hm) hr'
  exact P_of_factor (hq _ (hm hw)) (hu _ (hm hw)).ne' (hp _ (hm hw))

lemma arrival (h : locus p v) (hf : flat p v) (hδ : p.δ = 0)
    (hr : p.regular Q) (hQ : 4 ≤ Q) (ho : p.transShot σ Q) :
    p.arrival σ Q ∈ Ioo 0 (1/2) ∧ potential v (p.arrival σ Q) = potential v Q := by
  obtain ⟨ht,hb,γ,hd,hz,he,_⟩ := ho.hits
  have hm := domain h hf hδ hr hQ hd hz
  have hd' (t) (ht' : t ∈ Icc 0 (p.shot σ Q).1) :=
    integral_deriv h hf hδ (hd _ ht') (hm t ht').1 (hm t ht').2.1 (hm t ht').2.2
  have hv := constant_of_has_deriv_right_zero
    (fun t ht' => (hd' _ ht').continuousAt.continuousWithinAt)
    (fun t ht' => (hd' _ (Ico_subset_Icc_self ht')).hasDerivWithinAt)
    _ (right_mem_Icc.mpr ht.le)
  have hp := (hm _ (right_mem_Icc.mpr ht.le)).1
  simp only [Function.comp_apply,he,hz,hδ,integral,R,q_upperTurn] at hv
  rw [he] at hp
  simpa [q,upperTurn] using And.intro (And.intro hp hb.2) hv

theorem closed (h : locus p v) (hf : flat p v) (hδ : p.δ = 0)
    (hQ : 4 ≤ Q) (ho : p.openTurn Q) : p.f Q = 0 := by
  obtain ⟨hl,he⟩ := arrival h hf hδ ho.1 hQ ho.2.1
  obtain ⟨hr,he'⟩ := arrival h hf hδ ho.1 hQ ho.2.2
  exact sub_eq_zero.mpr ((potential_strict hf.1).injOn hl hr (he.trans he'.symm))

end CrossZero.Params.LV
