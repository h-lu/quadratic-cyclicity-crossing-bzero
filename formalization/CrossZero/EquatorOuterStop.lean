module

public import CrossZero.EquatorOuterEstimate

@[expose] public section

/-! Both critical slow polynomials are handled through the open
paths of the actual field. The two signs are reversed by reflection. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {N : ℕ}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Peak (twist untwist twist_c twist_zero twist_cancel)
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {ρ : ι → ℝ} {j r β : ℝ}
variable (f g)

lemma limit_feet (hz : Tendsto Z F (𝓝 (ray a β))) :
    Tendsto (fun i => lFoot f (Z i)) F (𝓝 0) ∧
    Tendsto (fun i => rFoot g (Z i)) F (𝓝 0) :=
  ⟨((f.Y_t β).comp hz).snd_nhds.snd_nhds,
    ((g.Y_t (-β)).comp ((rev_t a β).comp hz)).snd_nhds.snd_nhds⟩

include f g in
lemma outer_bound [NeBot F] (hz : Tendsto Z F (𝓝 (ray a β)))
    (hv : ∀ᶠ i in F, Outer c (Z i)) : |β| ≤ 2 := by
  have hh := ((hz.eventually (outer_paths f g β)).and hv).mono fun _ hi => hi.1 hi.2
  obtain ⟨hl,hr⟩ := limit_feet f g hz
  have hx : β^2 ≤ 4*1 := Chart.large_restrict (p := large a β) hz.fst_nhds
    hz.snd_nhds.fst_nhds hl hr (hh.mono fun _ hi => hi.1) (hh.mono fun _ hi => hi.2) rfl
  rw [abs_le];constructor <;> nlinarith

lemma correction_c (β : ℝ) : ContinuousAt (correction f g) (ray a β) := by
  have hl := (f.adjust_c (p := large a β) rfl rfl rfl).continuousAt
  have hr := (g.adjust_c (p := large (-a) (-β)) rfl rfl rfl).continuousAt
  change ContinuousAt g.adjust (ray (-a) (-β)) at hr
  rw [← rev_ray] at hr
  exact (hr.comp (x := ray a β) (f := revZ) (revZ_c (s := 1)).continuous.continuousAt).sub hl

include f g in
lemma outer_critical (hs : b.Slow c) (hz : Tendsto Z F (𝓝 (ray a β)))
    (hv : ∀ᶠ i in F, Outer c (Z i)) :
    (β = -2 → Tendsto (fun i => measure c (Z i)) F atTop) ∧
    (β = 2 → Tendsto (fun i => measure c (Z i)) F atBot) := by
  let p := large a β
  obtain ⟨_,hl⟩ := f.near_at (p := p) hs rfl rfl rfl
  obtain ⟨_,hr⟩ := g.near_at (p := p.flip) hs (by simp [p,large,Settings.δ]) rfl rfl
  have hK : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨hy,hu⟩ := limit_feet f g hz
  have hh := ((hz.eventually (outer_paths f g β)).and hv).mono fun _ hi =>
    And.intro (hi.1 hi.2).1 (And.intro (hi.1 hi.2).2 hi.2.1.2.2.2)
  have hc := (correction_c f g β).tendsto.comp hz
  have he := ((hz.eventually (measure_eq f g β)).and hv).mono fun _ hi => (hi.1 hi.2).symm
  constructor
  · intro hb
    have ht : Tendsto (fun i => gapCost f g (Z i)) F atTop :=
      (hl.critical_pair hr f.station.exit.scale hK hK rfl rfl rfl hb le_rfl le_rfl
        hz.fst_nhds hz.snd_nhds.fst_nhds hy hu hh).2
    exact (ht.atTop_add hc).congr' he
  intro hb
  have ht : Tendsto (fun i => gapCost f g (Z i)) F atBot :=
    (hl.critical_negative hr f.station.exit.scale hK hK rfl rfl rfl hb le_rfl le_rfl
      hz.fst_nhds hz.snd_nhds.fst_nhds hy hu hh).2
  exact (ht.atBot_add hc).congr' he

theorem outer_exclude [NeBot F] (hm : f.U = g.U) (hM : Fits M a 1) (ha : a = 0)
    (hs : b.Slow c) (hz : Tendsto Z F (𝓝 (ray a β)))
    (ht : Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (ray 0 1)))
    (hρ : Tendsto ρ F (𝓝 β)) (hp : ∀ᶠ i in F, ρ i ≠ 0)
    (hd : Tendsto (fun i => (Z i).2.1.δ/ρ i) F (𝓝 0))
    (hv : ∀ᶠ i in F, Outer c (Z i)) : ∀ᶠ i in F, measure c (Z i) ≠ 0 := by
  rcases (outer_bound f g hz hv).eq_or_lt with h|h
  · have hh := outer_critical f g hs hz hv
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp h with he|he
    · exact ((hh.2 he).eventually (eventually_lt_atBot 0)).mono fun _ hi => hi.ne
    exact ((hh.1 he).eventually (eventually_gt_atTop 0)).mono fun _ hi => hi.ne'
  have hc := ray_measure f g hm hM ha h hz ht hρ hp hd hv
  have hn := div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos)
    (Real.sqrt_pos_of_pos (Horizontal.gap_pos h))
  filter_upwards [hc.eventually (gt_mem_nhds hn)] with i hi he
  rw [he,zero_div] at hi
  exact hi.false

end CrossZero.UpperArc.Equator
