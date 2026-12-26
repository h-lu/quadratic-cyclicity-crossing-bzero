module

public import CrossZero.TripleLarge

@[expose] public section

/-! A regular turn arbitrarily close to the finite upper saddle
has two genuine bottom hits along the realization family. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

open Peak

lemma peak_boundary (hM : 1 ≤ M) (ha : ‖ref a‖ < M) (hg : -1 ≤ γ)
    (f : Shot w c v a J) :
    ∀ᶠ z : Zoom in 𝓝 (0,bounded a (-1) (-a) γ,0), 0 < z.1 → z.2.1.m = 1 →
      0 < f.endpoint z → Free b c (zoom z).1 ((zoom z).1.m*f.f.star (zoom z).1) := by
  let q := bounded a (-1) (-a) γ
  have hq : 0 ≤ quadratic q (pos (-a)) := by
    change 0 ≤ (pos (-a))^2 - -a*pos (-a)+γ
    rw [pos_eq]
    linarith
  have ht : 0 < 2*pos (-a) - q.b := by
    change 0 < 2*pos (-a) - -a
    linarith [pos_pos a,pos_pos (-a),Peak.gap_eq a]
  have he := w.free_near (p := q) hM ha rfl rfl (pos_pos (-a)).le ht hq
    f.exit f.norm f.level.1
  have hl := (Shot.star_c (p := q) rfl rfl f).continuousAt.tendsto
  have h₁ : f.f.star (zoom (0,q,0)).1 = pos (-a) := by
    rw [zoom_zero (show q.δ = 0 from rfl)]
    exact f.f.star0
  rw [h₁] at hl
  have hs : Tendsto f.starY (𝓝 (0,q,0)) (𝓝 (0,q,pos (-a))) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds hl)
  filter_upwards [hs.eventually he,hl.eventually (lt_mem_nhds (pos_pos (-a)))]
    with z hi hz hr hm hp
  exact hi hr hm hz.le hp

lemma peak_pass (f : Shot w c v a J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
      (Free b c x.1 0 ∨ Free b c x.1 (x.1.m*f.f.star x.1)) → 0 < f.tail x := by
  filter_upwards [f.good,f.f.smooth.continuousAt.eventually (lt_mem_nhds f.f.positive)]
    with x hi hx hm ht hf
  have hh := hi hm ht
  apply hh.positive.mp
  apply hh.domain.mpr
  rcases hf with h|h
  · exact h.allowed hh.range.1 hh.range.1.le
  exact h.allowed hh.range.1 (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_pos (f.weight_pos ht) hx).le) hm.le)

lemma rev_bound (a k γ : ℝ) :
    revZ (0,bounded a k (-a) γ,0) = (0,bounded (-a) k (-(-a)) γ,0) := by
  simp [revZ,swap,bounded,Settings.flip,Settings.m,Settings.a,Settings.k,Settings.b,
    Settings.g,Settings.δ]

lemma peak_rays (s : ScaleData (U : Filter ι) P h K d a (-1)) (hM : Fits M a (-1))
    (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ i in (U : Filter ι), let y := (physical c (h i) (P i) 0).1
      (Free b c y 0 ∨ Free b c y (y.m*f.f.star y)) ∧
      (Free b c y.flip 0 ∨ Free b c y.flip (y.flip.m*g.f.star y.flip)) := by
  rcases scales s with ⟨γ,hγ,hg⟩|q
  · have hl := s.normalized_limit c hg
    have hr := (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp hl
    rw [rev_bound] at hr
    filter_upwards [hl.eventually (peak_boundary hM.1 hM.2.1 hγ f),
      hr.eventually (peak_boundary hM.1 hM.2.2 hγ g),peak_ends s hg f g,
      s.represents f.exit.scale] with i hi hh he hp
    dsimp only
    rw [← hp.2]
    refine ⟨Or.inr (hi hp.1 rfl he.1),Or.inr ?_⟩
    have h' := hh hp.1 rfl he.2
    rw [Function.comp_apply,revZ_zoom] at h'
    exact h'
  filter_upwards [no_stops s q f.exit.scale hM b] with i hi
  exact ⟨Or.inl hi.1,Or.inl hi.2⟩

theorem peak_open (s : Peak.Limit (U : Filter ι) P h u a)
    (hr : ∀ᶠ i in (U : Filter ι), Pick K d (P i))
    (hu : ∀ᶠ i in (U : Filter ι), (P i).regular (u i)) :
    ∀ᶠ i in (U : Filter ι), (P i).openTurn (u i) := by
  have t : ScaleData (U : Filter ι) P h K d a (-1) :=
    ⟨s.field,s.small,s.pos,s.tilt,s.force,hr⟩
  obtain ⟨M,hM,b,w,he⟩ := Peak.pair a 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,g,_⟩ := hJ.exists
  have hl := s.coord_limit f
  filter_upwards [s.coord_correct f,hu,peak_rays t hM f g,hl.eventually (peak_pass f),
    ((swap_t a).comp hl).eventually (peak_pass g),hl.eventually (both_near f g),
    hl.eventually (open_near f g 0)] with i hi hx hp h₁ h₂ h₃ h₄
  obtain ⟨hm,ht,he',hq⟩ := hi hx
  have ho := (h₄ hm ht).2.2.mp ((h₃ hm ht).2.mpr ⟨h₁ hm ht hp.1,h₂ hm ht hp.2⟩)
  rwa [he',hq] at ho

end CrossZero.Realization
