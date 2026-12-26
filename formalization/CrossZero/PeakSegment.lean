module

public import CrossZero.PeakAlong

@[expose] public section

/-! Uniform bounds on translated compact segments. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


lemma on_segment {l : ℝ} {P : ι → ℝ → Prop}
    (h : ∀ t ∈ Icc 0 l, ∀ᶠ z : ι × ℝ in F ×ˢ 𝓝 t, P z.1 z.2) :
    ∀ᶠ i in F, ∀ t ∈ Icc 0 l, P i t := by
  have h' : ∀ᶠ z : ι × ℝ in F ×ˢ 𝓝ˢ (Icc 0 l), P z.1 z.2 :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall h
  exact h'.curry.mono fun _ hi => hi.self_of_nhdsSet

lemma bound_segment {l : ℝ} {U : ι → ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 l, ∃ d, Tendsto (fun z : ι × ℝ => U z.1 z.2) (F ×ˢ 𝓝 t) (𝓝 d)) :
    ∀ᶠ B in (atTop : Filter ℝ), ∀ᶠ i in F, ∀ t ∈ Icc 0 l, U i t < B := by
  refine Eventually.curry (p := fun x : ℝ × ι => ∀ t ∈ Icc 0 l, U x.2 t < x.1) ?_
  apply on_segment
  intro t ht
  obtain ⟨d,hd⟩ := h t ht
  have ha : Tendsto (fun x : (ℝ × ι) × ℝ => (x.1.2,x.2)) ((atTop ×ˢ F) ×ˢ 𝓝 t) (F ×ˢ 𝓝 t) :=
    (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
  have hb : Tendsto (fun x : (ℝ × ι) × ℝ => x.1.1) ((atTop ×ˢ F) ×ˢ 𝓝 t) atTop :=
    tendsto_fst.comp tendsto_fst
  filter_upwards [(hd.comp ha).eventually (gt_mem_nhds (lt_add_one d)),
    hb.eventually (eventually_gt_atTop (d+1))] with x h₁ h₂
  exact h₁.trans h₂

namespace Shot

def Segment (j : Shot w c v a J) (z : Zoom) (t : ℝ) :=
  0 < j.capAt z t ∧ HasDerivAt (j.costAt z) (-1/j.capAt z t) t ∧
    HasDerivAt (j.capAt z) (capSlope w c v (j.moved z t)) t

lemma segment (j : Shot w c v p.a J) (hd : p.δ = 0) (hk : p.k = -1)
    (hz : Tendsto Z F (𝓝 (0,p,0))) (l : ℝ) :
    ∀ᶠ i in F, ∀ t ∈ Icc 0 l, 0 < (Z i).1 → j.Live (zoom (Z i)) → j.Segment (Z i) t := by
  have hh : ∀ᶠ i in F, ∀ t ∈ Icc 0 l, 0 ≤ t → 0 < (Z i).1 → j.Live (zoom (Z i)) →
      j.Segment (Z i) t := by
    apply on_segment
    intro t ht
    have hp : 0 ≤ pos (-p.a)+t := add_nonneg (pos_pos _).le ht.1
    have h₁ := j.moved_t hd hk (hz.comp (tendsto_fst (g := 𝓝 t))) tendsto_snd
    have h₂ := (zoom_c (s := 1)).continuous.continuousAt.tendsto.comp h₁
    rw [zoom_zero hd,hk] at h₂
    have h₃ := w.denominator_near (Nat.succ_pos _) j.exit j.norm hp
      (V := fixedV v) j.level.1 contDiffAt_const
    have h₄ := (Shot.capacity_near hd hk j hp).of_le (by norm_num : (2:ℕ∞ω) ≤ 8)
    have h₅ : Tendsto (fun x : ι × ℝ => (zoom (Z x.1)).1.m * (j.L (zoom (Z x.1))+x.2))
        (F ×ˢ 𝓝 t) (𝓝 0) := by
      have he := (h₂.fst_nhds.fst_nhds.fst_nhds.mul h₂.snd_nhds)
      simp only [atLimit,zero_mul] at he
      exact he
    filter_upwards [h₁.eventually (h₄.eventually (by simp)),h₂.eventually h₃,
      h₅.eventually (gt_mem_nhds one_pos)] with x hx hv hi ht' hr hl
    obtain ⟨ha,hb⟩ := j.cost_deriv hr hl ht' hi hv.1 hv.2.1
    exact ⟨ha,hb,j.cap_deriv hx⟩
  exact hh.mono fun _ hi t ht => hi t ht ht.1

end Shot
namespace Dominant
variable (s : Dominant F Z ρ p β)
include s

lemma pull {ι' : Type*} {F' : Filter ι'} {u : ι' → ι} (hu : Tendsto u F' F) :
    Dominant F' (Z ∘ u) (ρ ∘ u) p β := by
  obtain ⟨b,hb⟩ := s.slow
  exact ⟨⟨s.lim.comp hu,s.force,s.drift,s.base,hu.eventually s.positive,s.scale.comp hu,
    s.tilt.comp hu,⟨b,hb.comp hu⟩,s.small.comp hu⟩,hu.eventually s.normalize⟩

lemma cap_bound (i₀ : Shot w c v p.a J) (i₁ : Shot w c v (-p.a) J) (l : ℝ) :
    ∀ᶠ B in (atTop : Filter ℝ), ∀ᶠ i in F, ∀ t ∈ Icc 0 l,
      Shot.capSlope w c v (i₀.moved (Z i) t) * i₁.capAt (revZ (Z i)) t < B := by
  apply bound_segment
  intro t ht
  have h₁ := i₀.moved_t s.drift s.force (s.lim.comp (tendsto_fst (g := 𝓝 t))) tendsto_snd
  have hr : Tendsto (fun i => revZ (Z i)) F (𝓝 (0,p.flip,0)) :=
    (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp s.lim
  have hd : p.flip.δ = 0 := by simp [s.drift]
  have h₂ := Shot.moved_t (p := p.flip) i₁ hd s.force (hr.comp
    (tendsto_fst (g := 𝓝 t))) tendsto_snd
  have h₃ := Shot.capacity_near s.drift s.force i₀ (add_nonneg (pos_pos (-p.a)).le ht.1)
  have h₄ := Shot.capacity_near (p := p.flip) hd s.force i₁ (add_nonneg (pos_pos (-p.flip.a)).le ht.1)
  exact ⟨_,((Shot.capSlope_c (h₃.of_le (by norm_num))).tendsto.comp h₁).mul
    (h₄.continuousAt.tendsto.comp h₂)⟩

lemma cap_gap [NeBot F] (hm : Match i₀ i₁) (h₀ : p.m = 1) (l : ℝ) :
    ∀ᶠ i in F, ∀ t ∈ Icc 0 l, ρ i <
      i₁.capAt (revZ (Z i)) t - i₀.capAt (Z i) t := by
  apply on_segment
  intro t ht
  have h := s.pull (tendsto_fst (g := 𝓝 t))
  obtain ⟨ha,_,hd⟩ := h.feet hm
  let R (x : ι × ℝ) := i₁.L (swap (zoom (Z x.1)))+x.2
  have he := h.capacity_ratio i₀ i₁ (add_nonneg zero_le_one ht.1)
    (ha.add tendsto_snd) (R := R) (by simpa only [R,Function.comp_apply,add_sub_add_right_eq_sub] using hd)
  have hl : 1 < 2*p.m*(1+t)^2 := by rw [h₀];nlinarith [ht.1]
  filter_upwards [he.eventually (lt_mem_nhds hl),h.positive] with x hx hp
  have hh := (one_lt_div hp).mp hx
  simp only [Shot.capAt,Shot.moved,revZ_zoom]
  exact hh

end Dominant
end CrossZero.UpperArc.Peak
