module

public import CrossZero.TripleRealize
public import CrossZero.Saturation

@[expose] public section

/-! On each small prescribed pair in the first row, every sufficiently
small nonzero α works. The α-neighbourhood here depends on the pair. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero.Power.Upper

variable {M ε : ℝ}

theorem three_shots (hM : 1024 ≤ M) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      ∃ D > 0, ∀ P : Params → Prop, (∀ᶠ p in 𝓝 (base x), P p) →
        ∀ᶠ a in 𝓝[≠] (0:ℝ), ∃ b : ℝ, P (x.1,x.2,a,b,a*D) ∧
          Params.SimpleShots (x.1,x.2,a,b,a*D) 3 M := by
  filter_upwards [four_signs hM] with x hx hk hs
  obtain ⟨S,b,D,L,Q,T,h,he,hd,hl,hq,ht,hu,h₁,h₂,h₃,h₄⟩ := hx hk hs
  refine ⟨D,hd,fun P hp => ?_⟩
  rw [← he] at hp
  have hneg := realize_signed h hl hq ht hu h₁ h₂ h₃ h₄ hp (σ := -1) (by norm_num)
  have hpos := realize_signed h hl hq ht hu h₁ h₂ h₃ h₄ hp (σ := 1) one_ne_zero
  have hn : Tendsto Neg.neg (𝓝[<] (0:ℝ)) (𝓝[>] 0) := by simpa using (tendsto_neg_nhdsLT (a := (0:ℝ)))
  rw [← nhdsLT_sup_nhdsGT,eventually_sup]
  constructor
  · filter_upwards [hn.eventually hneg] with a ha
    simpa only [he,mul_neg_one,neg_neg,base,Params.B,Params.k] using ha
  simpa only [he,mul_one,base,Params.B,Params.k] using hpos

theorem sharp_on_fibres (hε : 0 < ε) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      ∃ D > 0, ∀ η > 0, ∀ᶠ a in 𝓝[≠] (0:ℝ), ∃ b : ℝ, |b| < η ∧ |a*D| < η ∧
        Realizes (Y x.1 x.2 a b (a*D)) H 3 ε := by
  obtain ⟨M,_,hv⟩ := Params.realizes_of_simple hε
  filter_upwards [three_shots (le_max_left 1024 M),
    base_limit.eventually (eventually_eventually_nhds.mpr hv)] with x hx hh hk hs
  obtain ⟨D,hd,h⟩ := hx hk hs
  refine ⟨D,hd,fun η hη => ?_⟩
  have he : ∀ᶠ p in 𝓝 (base x), |p.b| < η ∧ |p.δ| < η := by
    have hb : Continuous (fun p : Params => |p.b|) := by unfold Params.b; fun_prop
    have hd' : Continuous (fun p : Params => |p.δ|) := by unfold Params.δ; fun_prop
    exact (hb.continuousAt.eventually (gt_mem_nhds (by simpa [Params.b,base] using hη))).and
      (hd'.continuousAt.eventually (gt_mem_nhds (by simpa [Params.δ,base] using hη)))
  filter_upwards [h _ (he.and hh)] with a ha
  obtain ⟨b,⟨⟨hb,hδ⟩,hr⟩,Q,hi,hq⟩ := ha
  exact ⟨b,hb,hδ,hr _ ⟨Q,hi,fun i => ⟨(le_max_right _ _).trans_lt (hq i).1,(hq i).2⟩⟩⟩

def threeSet (B k ρ : ℝ) : Set QuadField :=
  {X | (∃ a b δ : ℝ, X = Y B k a b δ) ∧ Realizes X H 3 ρ ∧ N X H ρ = 3 ∧
    ∀ Γ, IsLimitCycle X Γ → InTube H ρ Γ → IsHyperbolic X Γ}

theorem closure_three :
    ∃ r > 0, ∀ ρ ∈ Ioc 0 r, ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      Y x.1 x.2 0 0 0 ∈ closure (threeSet x.1 x.2 ρ) := by
  obtain ⟨r,hr,η,hη,hg⟩ := uniform_geometric
  have hu : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), ‖(base x).field - X_B 0‖ < η := by
    have ht := Params.field_continuous.continuousAt.tendsto.comp base_limit
    rw [Params.field_zero] at ht
    exact (ht.eventually (ball_mem_nhds _ hη)).mono fun _ hh => by rwa [dist_eq_norm] at hh
  refine ⟨r,hr,fun ρ hρ => ?_⟩
  filter_upwards [sharp_on_fibres hρ.1,hu] with x hx he hk hs
  obtain ⟨D,hd,ha⟩ := hx hk hs
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hp : ∀ᶠ p in 𝓝 (base x), dist (base x).field p.field < ε ∧
      ‖p.field-X_B 0‖ < η := by
    have hc := Params.field_continuous.continuousAt (x := base x)
    exact ((continuousAt_const.dist hc).eventually (gt_mem_nhds (by simpa using hε))).and
      ((hc.sub continuousAt_const).norm.eventually (gt_mem_nhds he))
  obtain ⟨t,ht,ht'⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨a,ha',b,hb,hδ,hr'⟩ := (((eventually_mem_set.mpr (ball_mem_nhds (0:ℝ) ht)).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and (ha t ht)).exists
  let p : Params := (x.1,x.2,a,b,a*D)
  have hd' : dist p (base x) < t := by
    simpa [p,base,Prod.dist_eq,max_lt_iff,Real.dist_eq,ht] using
      (show |a| < t ∧ |b| < t ∧ |a*D| < t from ⟨by simpa using ha',hb,hδ⟩)
  have hgeo := hg _ (ht' hd').2
  have hg' : geometricCount p.field (InTube H ρ) ≤ (3:ℕ) := by
    refine le_trans ?_ (by simpa using hgeo : geometricCount p.field (InTube H r) ≤ (3:ℕ))
    exact Set.encard_mono (fun Γ hΓ => ⟨hΓ.1,fun _ hz => (hΓ.2 hz).trans_le hρ.2⟩)
  have hh := hr'.exact_count nonempty_hemicycle isCompact_hemicycle hg'
  exact ⟨p.field,⟨⟨a,b,a*D,rfl⟩,hr',by simpa [p,Params.field,Params.B,Params.k,Params.α,Params.b,Params.δ] using hh.1,fun Γ hΓ hu' => (hh.2 Γ hΓ hu').1⟩,
    (ht' hd').1⟩

end CrossZero.Power.Upper
