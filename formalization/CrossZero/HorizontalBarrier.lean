module

public import CrossZero.HorizontalPassage

@[expose] public section

/-! Forward viability of a closed barrier in the scalar system,
including a stationary projected abscissa. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber
variable {c t r u v ε : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

def pairField (b : Chart K n) (c : ℝ) (p : Settings) (z : Plane) : Plane :=
  (b.heightSpeed c p z.1,-b.decay (c,ray p z.1)*z.2)

lemma pair_c (b : Chart K n) (c : ℝ) (hm : 0 < p.m) (hu : 0 < u) (v : ℝ) :
    ContDiffAt ℝ 1 (pairField b c p) (u,v) := by
  have hr : ContDiffAt ℝ 1 (fun z : Plane => (c,ray p z.1)) (u,v) :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_fst.prodMk
      (contDiffAt_const.div (contDiffAt_const.add contDiffAt_fst) (add_pos hm hu).ne')))
  have hd := (b.decay_c.of_le (show (1:ℕ∞ω) ≤ ↑(n+2:ℕ) by
    exact_mod_cast (show 1 ≤ n+2 by omega))).contDiffAt.comp _ hr
  have hp := (b.pi_c.of_le (show (1:ℕ∞ω) ≤ ↑(n+3:ℕ) by
    exact_mod_cast (show 1 ≤ n+3 by omega))).contDiffAt.comp _ hr
  exact (contDiffAt_fst.mul hp).prodMk (hd.neg.mul contDiffAt_snd)

lemma forward_piece (b : Chart K n) (c : ℝ) (hm : 0 < p.m)
    (hu : u ∈ Ioc (0:ℝ) r) (h : b.heightSpeed c p r ≤ 0) (v : ℝ) :
    ∃ f : ℝ → Plane, f 0 = (u,v) ∧ (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (pairField b c p (f t)) t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (f t).1 ∈ Ioc (0:ℝ) r := by
  by_cases hz : b.heightSpeed c p u = 0
  · let a := -b.decay (c,ray p u)
    refine ⟨fun t => (u,v*Real.exp (a*t)),by simp,Eventually.of_forall fun t => ?_,
      Eventually.of_forall fun _ => hu⟩
    have he := (hasDerivAt_const t u).prodMk ((((hasDerivAt_id' t).const_mul a).exp).const_mul v)
    refine he.congr_deriv ?_
    dsimp [pairField,a]
    rw [hz]
    congr 1
    ring
  obtain ⟨f,hf⟩ := (pair_c b c hm hu.1 v).exists_eventually_eq_hasDerivAt 0
  rw [← nhds_prod_eq] at hf
  have he := (show ContinuousAt (fun t : ℝ => ((u,v),t)) 0 by fun_prop).eventually hf
  have h0 := he.self_of_nhds.1
  have hd := he.self_of_nhds.2
  rw [h0] at hd
  have hx : HasDerivAt (fun t => (f (u,v) t).1) (b.heightSpeed c p u) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨f (u,v),h0,he.mono fun _ h => h.2,?_⟩
  have hl := hx.continuousAt.eventually (lt_mem_nhds
    (show 0 < (f (u,v) 0).1 by rw [h0];exact hu.1))
  rcases hu.2.eq_or_lt with e|ht
  · subst r
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds,(Chords.signs_of_deriv_neg hx
      (lt_of_le_of_ne h hz)).2] with t ht' hg
    rw [h0] at hg
    exact ⟨ht',hg.le⟩
  · have hr := hx.continuousAt.eventually (gt_mem_nhds
      (show (f (u,v) 0).1 < r by rw [h0];exact ht))
    exact ((hl.and hr).filter_mono nhdsWithin_le_nhds).mono fun t h => ⟨h.1,h.2.le⟩

lemma inward {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hf : HasDerivAt f (-L*f 0) 0) (hv : f 0 ∈ Icc (-ε) ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ Icc (-ε) ε := by
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), -ε ≤ f t := by
    rcases hv.1.eq_or_lt with he|ht
    · exact (Chords.signs_of_deriv_pos hf (by rw [← he];nlinarith)).2.mono
        fun t h => hv.1.trans h.le
    exact ((hf.continuousAt.eventually (lt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds).mono
      fun t h => h.le
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ ε := by
    rcases hv.2.eq_or_lt with he|ht
    · exact (Chords.signs_of_deriv_neg hf (by rw [he];nlinarith)).2.mono
        fun t h => h.le.trans hv.2
    exact ((hf.continuousAt.eventually (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds).mono
      fun t h => h.le
  exact hl.and hr

lemma Strip.barrier_piece (s : Strip b c p r ε) (h : b.heightSpeed c p r ≤ 0)
    (hu : u ∈ Ioc (0:ℝ) r) (hv : v ∈ Icc (-ε) ε) :
    ∃ f : ℝ → Plane, ∃ T > 0, f 0 = (u,v) ∧ ∀ t ∈ Icc (0:ℝ) T,
      HasDerivAt f (pairField b c p (f t)) t ∧ (f t).1 ∈ Ioc (0:ℝ) r ∧
      (f t).2 ∈ Icc (-ε) ε := by
  obtain ⟨f,h0,hf,hx⟩ := forward_piece b c s.ratio hu h v
  have hd := hf.self_of_nhds
  have hw : HasDerivAt (fun t => (f t).2) (-b.decay (c,ray p u)*(f 0).2) 0 := by
    rw [h0] at hd ⊢
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hi := inward (lt_trans (by norm_num) (s.decay _ (Ioc_subset_Icc_self hu))) s.width hw
    (by rw [h0];exact hv)
  obtain ⟨T,hT,hp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hf.filter_mono nhdsWithin_le_nhds).and (hx.and hi))
  refine ⟨f,T,hT,h0,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with he|he
  · subst t
    exact ⟨hd,by rw [h0]; exact hu,by rw [h0];exact hv⟩
  exact hp ⟨he,ht.2⟩

end CrossZero.Horizontal
