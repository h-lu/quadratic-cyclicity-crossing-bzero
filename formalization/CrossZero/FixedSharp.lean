module

public import CrossZero.FixedUpper

@[expose] public section

/-! Quantifiers for simultaneous attainment at one fixed base. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

variable {B ε η ρ : ℝ} {m : ℕ} {G : Graphic} {X : QuadField}

theorem Realizes.mono (h : Realizes X G m ε) (hle : ε ≤ ρ) : Realizes X G m ρ := by
  obtain ⟨γ,hi,hγ⟩ := h
  exact ⟨γ,hi,fun i => ⟨(hγ i).1,(hγ i).2.1,(hγ i).2.2.trans_le hle⟩⟩

theorem Realizes.le_count (h : Realizes X G m ε) (hne : G.Nonempty) (hc : IsCompact G) :
    m ≤ N X G ε := by
  classical
  obtain ⟨γ,hi,hγ⟩ := h
  have hs : ∀ Γ ∈ Finset.univ.image γ, IsLimitCycle X Γ ∧ InTube G ε Γ := by
    intro Γ hΓ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hΓ
    have hp := (hγ i).1.1
    exact ⟨(hγ i).1,inTube_of_hausdorffDist_lt hne hc (hp.nonempty.image _)
      ((periodicOrbit_isCompact hp).image continuous_poincareEmbed) (hγ i).2.2⟩
  refine le_iSup_of_le (Finset.univ.image γ) (le_iSup_of_le hs ?_)
  rw [Finset.sum_image hi.injOn]
  have hm (i) : limitCycleMultiplicity X (γ i) = 1 :=
    (isHyperbolic_iff_limitCycleMultiplicity_eq_one (hγ i).1.1).mp (hγ i).2.1
  simp [hm]

theorem SharpAt.le_capacity (h : SharpAt B m) (hη : 0 < η) (hρ : 0 < ρ) :
    m ≤ capacity B η ρ := by
  obtain ⟨X,_,hx,hr⟩ := h (min η ρ) (lt_min hη hρ)
  exact le_iSup_of_le X (le_iSup_of_le (hx.trans_le (min_le_left _ _))
    ((hr.mono (min_le_right _ _)).le_count (boundary_nonempty B) (boundary_compact B)))

theorem SharpAt.le_cyclicity (h : SharpAt B m) : m ≤ cyclicity B :=
  le_iInf fun _ => le_iInf fun hη => le_iInf fun _ => le_iInf fun hρ => h.le_capacity hη hρ

theorem sharpAt_iff_sequence :
    SharpAt B m ↔ ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = B) ∧
      Tendsto X atTop (𝓝 (X_B B)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) (boundary B) m ε := by
  constructor
  · intro h
    have ht : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    choose X hx using fun j : ℕ => h (1/((j:ℝ)+1)) (by positivity)
    refine ⟨X,fun j => (hx j).1,Metric.tendsto_nhds.mpr ?_,?_⟩
    · intro ε hε
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
      rw [dist_eq_norm]
      exact (hx j).2.1.trans hj
    · intro ε hε
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
      exact (hx j).2.2.mono (le_of_lt hj)
  · rintro ⟨X,hx,ht,he⟩ ε hε
    obtain ⟨j,hj,hr⟩ := ((ht.eventually (ball_mem_nhds _ hε)).and (he ε hε)).exists
    exact ⟨X j,hx j,by simpa only [mem_ball,dist_eq_norm] using hj,hr⟩

lemma Bstar_neg {k : ℝ} (hl : 0 < 1+4*k) (hu : k < 0) : Bstar k < 0 := by
  have hs := Real.sqrt_pos.mpr hl
  have ht : Real.sqrt (1+4*k) < 1 := by nlinarith [Real.sq_sqrt hl.le]
  have hq : 1 < q₀ k := (lt_div_iff₀ (by positivity : 0 < 1+Real.sqrt (1+4*k))).mpr
    (by linarith)
  have hq' : q₀ k < 2 := (div_lt_iff₀ (by positivity : 0 < 1+Real.sqrt (1+4*k))).mpr
    (by linarith)
  exact div_neg_of_neg_of_pos (sub_neg.mpr hq) (sub_pos.mpr hq')

theorem ProjectionSharp.zero_sharp (h : ProjectionSharp) : SharpAt 0 3 := by
  let a := fun j : ℕ => 1/((j:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hk : Tendsto (fun j => -a j) atTop (𝓝 0) := by simpa using ha.neg
  obtain ⟨b,δ,hb,hδ,he⟩ := h (fun _ => 0) (fun j => -a j) a tendsto_const_nhds hk ha
  let p : ℕ → Params := fun j => ((0,-a j,a j,b j,δ j):Params)
  have hp : Tendsto p atTop (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (hk.prodMk_nhds (ha.prodMk_nhds (hb.prodMk_nhds hδ)))
  refine sharpAt_iff_sequence.mpr ⟨fun j => (p j).field,fun _ => Y_p20 _ _ _ _ _,?_,?_⟩
  · simpa [Function.comp_def] using (Params.field_continuous.tendsto 0).comp hp
  intro ε hε
  filter_upwards [he ε hε,ha.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with j hj hs
  have ha' : 0 < a j := by unfold a; positivity
  have hk' := neg_neg_of_pos ha'
  have hl : 0 < 1+4*(-a j) := by linarith [show a j < 1/4 from hs]
  have hm : bound 0 (-a j) (a j) = 3 := ite_eq_left ⟨ha'.ne',hk',Bstar_neg hl hk'⟩
  rw [hm] at hj
  rw [boundary,ite_eq_right (lt_irrefl _)]
  exact hj

theorem ProjectionUpper.theorem1_iff (h : ProjectionUpper) :
    Theorem1 ↔ ∀ᶠ B in 𝓝 (0:ℝ), SharpAt B (fixedCount B) := by
  constructor
  · rintro ⟨_,_,r,hr,he⟩
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with B hB
    exact (he B (by simpa using hB)).2
  · intro hs
    refine ⟨h.uniform,?_,?_⟩
    · simpa [fixedCount] using hs.self_of_nhds
    obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hs.and h.fixed_upper)
    refine ⟨r,hr,fun B hB => ?_⟩
    obtain ⟨hl,hu⟩ := he (show dist B 0 < r by simpa using hB)
    exact ⟨le_antisymm hu hl.le_cyclicity,hl⟩

end CrossZero
