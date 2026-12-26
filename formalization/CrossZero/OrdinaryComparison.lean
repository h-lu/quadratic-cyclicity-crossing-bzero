module

public import CrossZero.OrdinaryFace

@[expose] public section

/-! The smooth comparison on the ordinary locus has a uniform
drift error. Both smooth quantities vanish exactly on the centre
sets in the positive-scale chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {M v c a k T : ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)} {p : Settings}

lemma OrdinaryAt.near (h : OrdinaryAt p T) (hr : Regular p.k T) :
    ∀ᶠ x : Family in 𝓝 (p,T), x.1.m = 1 → x.1.δ = 0 → OrdinaryAt x.1 x.2 := by
  obtain ⟨ρ,hρ,he⟩ := h.2.2.strong
  have hc : ContinuousAt (fun x : Family => (x.1,foot x.1.a x.1.k x.2)) (p,T) :=
    continuousAt_fst.prodMk ((hr.foot_c p.a 0).continuousAt.comp_of_eq
      (x := (p,T)) (f := footData) (footData_c (r := 1)).continuous.continuousAt rfl)
  filter_upwards [hc.eventually he] with x hx hm hd
  exact ⟨hm,hd,hx.ordinary hρ⟩

lemma BothOrd.near (h : BothOrd p T) (hr : Regular p.k T) :
    ∀ᶠ x : Family in 𝓝 (p,T), x.1.m = 1 → x.1.δ = 0 → BothOrd x.1 x.2 ∧ Regular x.1.k x.2 := by
  have ht : Tendsto swap (𝓝 (p,T)) (𝓝 (p.flip,T)) := (swap_c (r := 1)).continuous.tendsto _
  have hc : ContinuousAt (fun x : Family => (x.1.k,x.2)) (p,T) := by unfold Settings.k;fun_prop
  filter_upwards [h.1.near hr,ht.eventually (h.2.near hr),hc.eventually hr.near]
    with x hl hr' hg hm hd
  exact ⟨⟨hl hm hd,hr' hm (by simp [swap,hd])⟩,hg⟩

lemma BothOrd.comparison_c (h : BothOrd p T)
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ContDiffAt ℝ (n+1:ℕ) (comparison f g) (0,p,T) :=
  (((g.finite_c (p := p.flip) h.2).comp (0,p,T) (f := revZ) revZ_c.contDiffAt).sub
    (f.finite_c (p := p) h.1))

lemma BothOrd.estimate (h : BothOrd p T) (hM : Fits M p.a p.k)
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ∃ C > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,T), 0 < z.1 → z.2.1.m = 1 →
      Both f g (zoom z) ∧ |testD c z - comparison f g z| ≤ C*|z.2.1.δ| := by
  obtain ⟨C,hC,hf⟩ := f.ordinary h.1 hM
  obtain ⟨B,hB,hg⟩ := g.ordinary (p := p.flip) h.2 hM.neg
  have ht : Tendsto revZ (𝓝 ((0:ℝ),p,T)) (𝓝 ((0:ℝ),p.flip,T)) :=
    (revZ_c (s := 1)).continuous.tendsto _
  refine ⟨B+C,add_pos hB hC,?_⟩
  filter_upwards [hf,ht.eventually hg] with z hx hy hr hm
  obtain ⟨hl,h₁⟩ := hx hr hm
  obtain ⟨hr',h₂⟩ := hy hr hm
  rw [revZ_zoom] at hr' h₂
  have hb : Both f g (zoom z) := ⟨hl,hr'⟩
  have hj := (abs_sub _ _).trans (add_le_add h₂ h₁)
  rw [show (revZ z).2.1.δ = -z.2.1.δ from rfl,abs_neg,← add_mul] at hj
  refine ⟨hb,?_⟩
  rw [testD,← actual_zoom,heightQ,hb.action,comparison]
  convert hj using 2
  change _ = g.action (scaleD c z) (swap (zoom z)) - (g.finite (revZ z)+commonSlope c z.1)
    - (f.action (scaleD c z) (zoom z)-(f.finite z+commonSlope c z.1))
  ring

theorem BothOrd.vanish (h : BothOrd p T) (hM : Fits M p.a p.k)
    (f : Side w c v p.a p.k T) (g : Side w c v (-p.a) p.k T) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,T), 0 < z.1 → z.2.1.m = 1 → z.2.1.δ = 0 →
      (field c z).phaseDefect = 0 → comparison f g z = 0 ∧ numerator f g z = 0 := by
  obtain ⟨C,_,he⟩ := h.estimate hM f g
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,T)
  rw [zoom_zero h.1.2.1] at ht
  filter_upwards [he,ht.eventually (exact_center f g)] with z hz hx hr hm hd hp
  obtain ⟨hb,hh⟩ := hz hr hm
  rw [← actual_zoom] at hp
  have hv := (hx (by simp [zoom,hm,hr]) hp hd hb.passes').2 (scaleD c z)
  rw [actual_zoom] at hv
  have hu : testD c z = 0 := hv.self_of_nhds
  rw [hu,hd,abs_zero,mul_zero,zero_sub,abs_neg,abs_nonpos_iff] at hh
  obtain ⟨d,hpos,hd'⟩ := hb.numerator_sign hr
  have hn : deriv ((field c z).D (scaleD c z)) (heightQ c z) = 0 :=
    hv.deriv.self_of_nhds.trans (deriv_const _ _)
  rw [hd'] at hn
  exact ⟨hh,(mul_eq_zero.mp hn).resolve_left hpos.ne'⟩

end CrossZero.UpperArc
