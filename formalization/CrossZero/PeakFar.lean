module

public import CrossZero.PeakNormalized

@[expose] public section

/-! The finite saddle comparison in the larger slow scale for
comparable asymmetries, including a limiting double slow root. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β γ B : ℝ}

namespace Limit
variable [NeBot F] (s : Limit F P h u a)
include s


omit [NeBot F] in
lemma force_negative : ∀ᶠ i in F, (P i).k < 0 := by
  filter_upwards [s.force.eventually (gt_mem_nhds (neg_lt_zero.mpr one_pos))] with i hk
  exact ((div_neg_iff.mp hk).resolve_left (fun h => h.2.not_ge (sq_nonneg _))).1

theorem far_comparable
    (hL : Tendsto L F (𝓝 0)) (hB : ∀ᶠ i in F, 0 < L i ∧ (P i).B = L i^2)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 0))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (ha : ∀ᶠ i in F, 0 < (P i).α)
    (hβ : Tendsto (fun i => (P i).b/L i/tiltOf P h i) F (𝓝 B))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i))
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1)) :
    ∀ᶠ i in F, x i ≤ u i → (P i).D 1 (x i) = 0 →
      CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  obtain ⟨_,_,_,_,he⟩ := pair a 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨_,hj⟩ := hc.exists
  obtain ⟨_,f,g,hmatch⟩ := hj.exists
  have hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hB] with i hi
    rw [hi.2,div_self (pow_pos hi.1 2).ne']
  have hl := hB.mono fun _ hi => hi.1
  have hr := s.norm_ratios c hL hl hm hb hg ha hβ hd
  have he' := hr.from_large hmatch rfl rfl
  have hp : ∀ᶠ i in F, Polar (P i).signedPhase (f.endpoint (family c L h P i))
      (g.endpoint (revZ (family c L h P i))) := by
    have hh : 0 < leading (Far.preset a (-1) β,Peak.pos (-a)) := by
      norm_num [leading,Far.preset,Settings.m,Settings.g]
    filter_upwards [(hr.end_limit f).eventually (lt_mem_nhds hh),
      signed_on_negative s.field s.force_negative,ha,hB] with i hi hs hα hb'
    exact ⟨fun _ _ => hs hα (hb'.2.trans_gt (pow_pos hb'.1 2)),fun h _ => (hi.not_ge h).elim⟩
  have hcut : CutRule F P h a := by
    intro v v' T T' h₁ _ _ hv _
    exact (h₁.far_cut hL hB hm hb hv ha hβ hr.small).mono fun _ hi => hi.2.2
  exact comparable s (represents f.exit.scale hl) hr one_pos hmatch he' hp hcut hu hx

end Limit
end CrossZero.UpperArc.Peak
