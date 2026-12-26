module

public import CrossZero.RadiusNearest

@[expose] public section

/-! The two thresholds and both unique nearest points, for one common
tube.  The coefficient bound for e is uniform in D. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

lemma reference_limit : Tendsto (fun D => X_B (-D)) (𝓝 0) (𝓝 (X_B 0)) := by
  simpa only [Function.comp_def,neg_zero] using
    (continuous_X_B.comp continuous_neg).tendsto (0:ℝ)

lemma fix_limit : Tendsto Rfix (𝓝 0) (𝓝 0) := by
  have ht := (closest_limit.sub reference_limit).norm
  simp only [sub_self,norm_zero] at ht
  exact ht.congr (fun D => fix_dist D)

lemma all_limit : Tendsto Rall (𝓝 0) (𝓝 0) := by
  have ht := ((closest_limit.comp root_limit).sub reference_limit).norm
  simp only [sub_self,norm_zero] at ht
  exact ht.congr (fun D => all_dist D)

lemma close_sharp {ρ : ℝ} (hr : 0 < ρ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), Approximable ρ (closest β) := by
  filter_upwards [self_mem_nhdsWithin,solution.filter_mono nhdsWithin_le_nhds,
    (foot_limit.eventually (approximable hr)).filter_mono nhdsWithin_le_nhds] with β hb h he
  exact he hb h.2

def Exact : Prop := ∃ r > 0, ∀ ρ ∈ Ioc 0 r, ∃ η > 0, ∀ D ∈ Ioo 0 η,
    Nearest true ρ D (closest D) (Rfix D) ∧
    Nearest false ρ D (closest (root D)) (Rall D) ∧
    ∀ e ∈ Ioo 0 η, Threshold true ρ D e (Rfix D) ∧ Threshold false ρ D e (Rall D)

theorem exact_radii : Exact := by
  obtain ⟨r,hr,b,hb,h⟩ := tube
  obtain ⟨c,hc,he⟩ := comparison
  let a := min b c
  have ha : 0 < a/2 := half_pos (lt_min hb hc)
  refine ⟨r,hr,fun ρ hρ => ?_⟩
  have hn (Y) (hy : Y ∈ ball (X_B 0) a) := h ρ hρ.2 Y
    (ball_subset_ball (min_le_left b c) hy)
  have hcl (Y) (hy : Y ∈ ball (X_B 0) a) : Y ∈ ball (X_B 0) c :=
    ball_subset_ball (min_le_right b c) hy
  have hs := close_sharp hρ.1
  have ht : ∀ᶠ D in 𝓝[>] (0:ℝ), Nearest true ρ D (closest D) (Rfix D) ∧
      Nearest false ρ D (closest (root D)) (Rall D) ∧
      ∀ e ∈ Ioo 0 (a/2), Threshold true ρ D e (Rfix D) ∧ Threshold false ρ D e (Rall D) := by
    filter_upwards [Ioo_mem_nhdsGT ha, he, root_right.eventually he, hs, root_right.eventually hs,
      (fix_limit.eventually (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds,
      (all_limit.eventually (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds,
      free_target.filter_mono nhdsWithin_le_nhds,two_near hρ.1] with D hd hf hu hs' hu' hfix hall hp h₂
    have nf : Nearest true ρ D (closest D) (Rfix D) :=
      nearest_of_comparison hd.1 hd.2 (fun _ => rfl) (fix_dist D) hfix hs' hf.1
        (fun Y hy => ⟨(hn Y hy).1,(hn Y hy).2.1,(hn Y hy).2.2 _ _⟩)
        (fun Y hy hY hy' => hf.2 D Y (hcl Y hy) hy' (.inl (hY rfl)))
    have nu : Nearest false ρ D (closest (root D)) (Rall D) :=
      nearest_of_comparison hd.1 hd.2 (by simp [eligible]) (all_dist D) hall hu' hu.1
        (fun Y hy => ⟨(hn Y hy).1,(hn Y hy).2.1,(hn Y hy).2.2 _ _⟩)
        (fun Y hy _ hy' => hu.2 D Y (hcl Y hy) hy' (.inr hp.2))
    refine ⟨nf,nu,fun e he' => ?_⟩
    have hl (Y) (hy : ‖Y-X_B (-D)‖ ≤ e) := (hn Y (inside hd.1 hd.2 (hy.trans_lt he'.2))).1
    exact ⟨maximum_of_nearest nf hs' hl (h₂ e he'.1),maximum_of_nearest nu hu' hl (h₂ e he'.1)⟩
  obtain ⟨η,hη,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨min η (a/2),lt_min hη ha,fun D hD => ?_⟩
  obtain ⟨nf,nu,hm⟩ := ht' (show D ∈ Ioo 0 η from ⟨hD.1,hD.2.trans_le (min_le_left _ _)⟩)
  exact ⟨nf,nu,fun e he' => hm e ⟨he'.1,he'.2.trans_le (min_le_right _ _)⟩⟩

end CrossZero.Radius
