module

public import CrossZero.SaddleCompact
public import CrossZero.UpperAttain

@[expose] public section

/-! Passing from the intrinsic defect to the prescribed B,k and
the same first variation used for the compact sign tests. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

def dir (B k K : ℝ) := -q₀ k + Mixed.gap B k * ((q₀ k)^2-K)

variable {S : Data} {M r η L t B k : ℝ}

lemma central_top (h : Saddle S M) (hk : k < 0) (hm : 0 < 1+4*k) (hu : S.U = top k) :
    central S = q₀ k := by
  have he : 0 < S.U-1 := by linarith [h.low,h.high]
  rw [central,div_eq_iff he.ne',hu,top]
  have hp := q₀_pos k
  have hn := hk.ne
  field_simp
  linarith [q₀_identity hm.le]

lemma defect_top (h : Saddle S M) (hk : k < 0) (hm : 0 < 1+4*k) (hu : S.U = top k)
    (hd : S.d = -2*B) : defect S = 2*(B-Bstar k) := by
  have hp := h.pole_pos
  have hs : Bstar k * pole S = -1 := by rw [pole,hu,star_top hk hm]
  rw [defect,hd]
  field_simp
  linarith

lemma gap_eq (B : ℝ) (hm : 0 < 1+4*k) : Mixed.gap B k = (B-Bstar k)*Mixed.gain k := by
  rw [Mixed.gap,sub_mul,Mixed.star_mul hm]

lemma gap_bounds :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, Bstar x.2 < x.1 →
      0 < 1+4*x.2 ∧ 0 < Mixed.gap x.1 x.2 ∧ Mixed.gap x.1 x.2 < 2*(x.1-Bstar x.2) := by
  have hk : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  have hc : ∀ᶠ k in 𝓝 (0:ℝ), 0 < 1+4*k :=
    (show Continuous (fun k : ℝ => 1+4*k) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [hk.eventually hc,hk.eventually Mixed.gain_positive,hk.eventually
    (Mixed.gain_smooth.continuousAt.eventually (gt_mem_nhds
      (show Mixed.gain 0 < 2 by rw [Mixed.gain_zero]; norm_num)))] with x hm hg hu hs
  rw [gap_eq _ hm,mul_comm (2:ℝ)]
  exact ⟨hm,mul_pos (sub_pos.mpr hs) hg,mul_lt_mul_of_pos_left hu (sub_pos.mpr hs)⟩

lemma A_first (h : Saddle S M) (b D Q : ℝ) :
    A S 1 b D Q = first S Q + b*mass S Q - D*((1-S.d)*inverse S Q) := by
  have hw : damp S 1 b D = fun r =>
      1*(1*id r+b*(fun _ : ℝ => (1:ℝ)) r) + (-D*(1-S.d))*(1/r) := by
    funext r
    unfold damp id
    ring
  have hc : ContinuousOn (fun r : ℝ => 1*id r+b*1) (Ioi 0) := by fun_prop
  unfold A first mass inverse
  rw [hw,moment_linear h.basic.lp h.pos _ _ _ hc inv_cont,
    moment_linear h.basic.lp h.pos _ _ _ continuousOn_id continuousOn_const]
  ring

lemma base_params {x : ℝ × ℝ} (hh : ref S = base x) :
    S.d = -2*x.1 ∧ S.c = -x.2 := by
  change (-S.d/2,-S.c,(0:ℝ),(0:ℝ),(0:ℝ)) = (x.1,x.2,0,0,0) at hh
  simp only [Prod.mk.injEq] at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2.1]⟩

lemma defect_small (L : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, (2*(x.1-Bstar x.2))*L ≤ 1 := by
  have hs : ContinuousAt (fun x : ℝ × ℝ => Bstar x.2) 0 :=
    continuousAt_Bstar_zero.comp (x := (0:ℝ × ℝ)) (f := fun x : ℝ × ℝ => x.2) continuousAt_snd
  have hc : ContinuousAt (fun x : ℝ × ℝ => (2*(x.1-Bstar x.2))*L) 0 := by fun_prop
  exact (hc.eventually (gt_mem_nhds (by norm_num [Bstar_zero]))).mono fun _ h => le_of_lt h

theorem saddle_positive (M K : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      ∀ S, Saddle S M → S.U = top x.2 → ref S = base x →
        0 < A S 1 (dir x.1 x.2 K) 0 S.U := by
  let L := 64*(|K|+1)
  have hl : 0 < L := by unfold L; positivity
  let η := (1/8)/L
  have hη : 0 < η := by unfold η; positivity
  have he : L*η ≤ 1/8 := le_of_eq (mul_div_cancel₀ _ hl.ne')
  obtain ⟨t,ht,hc⟩ := cut_near hη
  have hb : Tendsto (fun x : ℝ × ℝ => -2*x.1) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ × ℝ => -2*x.1) by fun_prop).tendsto 0
  filter_upwards [width_eventually M hl ht.1 ht.2,defect_small L,gap_bounds,
    hb.eventually (gt_mem_nhds hη)] with x hw hsm hg hη' hk hs S h hu hh
  obtain ⟨hd,he'⟩ := base_params hh
  obtain ⟨hm,hg₁,hg₂⟩ := hg hs
  have hz := defect_top h hk hm hu hd
  rw [← hz] at hg₂ hsm
  have hp := hg₁.trans hg₂
  have h₁ := first_strict h hp hl hη (hd.trans_le (le_of_lt hη')) he ht.2 hc
    (hw hk S h hd he' hu) hsm
  have h₂ : -(dir x.1 x.2 K) ≤ central S + defect S*(L/64) := by
    rw [dir,central_top h hk hm hu,show L/64 = |K|+1 by unfold L; ring]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self K) hg₁.le,
      mul_le_mul_of_nonneg_right hg₂.le (abs_nonneg K),mul_pos hg₁ (sq_pos_of_pos (q₀_pos x.2))]
  rw [A_first h,zero_mul,sub_zero]
  linarith [mul_le_mul_of_nonneg_right h₂ (mass_pos h).le]

end CrossZero.Power.Upper
