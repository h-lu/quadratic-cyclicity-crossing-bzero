module

public import CrossZero.CuspPeakStop

@[expose] public section

/-! The centre coordinates retain a positive signed gap in every
bounded inner limit, including a family tangent to the centre surface. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

open Center
variable {B : Record → Zoom} {β γ m : ℝ} {L H : Record → ℝ}

def Modes (F : Filter Record) (B : Record → Zoom) (m γ : ℝ) :=
  (m = 1 ∧ ∀ᶠ i in F, (B i).2.1.m = 1) ∨ (m = 0 ∧ γ = 1)

lemma inner_modes (q : Sizes (U.bind V : Filter Record) Prod.fst H L m β γ)
    (h : ∀ᶠ i in (U : Filter Record), Inner (V i) A i (B i) M ∧ Fixed c i (B i))
    (he : ∀ i, (A i).2.1.m = H i/L i) : Modes (U : Filter Record) B m γ := by
  rcases q.cases with ⟨hm,rfl⟩|⟨hm,hg,_⟩
  · left
    refine ⟨hm,?_⟩
    filter_upwards [h,nested.mp q.pos] with i hi hp
    exact tendsto_nhds_unique_of_eventuallyEq
      hi.1.index.snd_nhds.fst_nhds.fst_nhds.fst_nhds tendsto_const_nhds
      (hp.mono fun u hu => (he u).trans (div_self hu.ne'))
  exact Or.inr ⟨hm,hg⟩

lemma fixed_center {F : Filter Record} (hc : 0 < c)
    (ht : Tendsto B F (𝓝 (0,bounded a k β γ,0)))
    (hs : ∀ᶠ i in F, Fixed c i (B i)) (hm : ∀ᶠ i in F, (B i).2.1.m = 1) :
    ∃ X : Record → Center.Data, Tendsto X F (𝓝 (origin a k 0 (γ-k) (β+a),0)) ∧
      ∀ᶠ i in F, chartZ c (X i) = B i ∧ 0 < rad (X i).1 ∧
        SmallDrift (UpperArc.field c (chartZ c (X i))) ∧ 0 < (X i).1.1.2 := by
  let X := decodeZ c ∘ B
  have hx := (decode_limit c a k 0 β γ).comp ht
  have hy : Tendsto (fun i => (X i).1.1.1.1) F (𝓝 (basePt k 0)) :=
    hx.fst_nhds.fst_nhds.fst_nhds.fst_nhds
  refine ⟨X,hx,?_⟩
  filter_upwards [hy.eventually (ok c k 0),hs,hm] with i hi hh hu
  have he : chartZ c (X i) = B i := chartZ_decode c hu
  have hf := (congrArg (UpperArc.field c) he).trans hh.field
  have hp : 0 < scale c (X i) := mul_pos hc hh.pos
  have hα : 0 < (X i).1.1.1.2 := hh.tilt hc
  have hδ := hh.row.signed
  rw [← hf,chartZ_signed hi,coef,← mul_assoc] at hδ
  exact ⟨he,hh.pos,hf.symm ▸ hh.drift,pos_of_mul_pos_right hδ
    (mul_pos (pow_pos hp 3) hα).le⟩

lemma fixed_peak_sign {F : Filter Record}
    (ht : Tendsto B F (𝓝 (0,((m,a),(-1,β),(γ,0)),0)))
    (hs : ∀ᶠ i in F, Fixed c i (B i)) (hm : Modes F B m γ)
    (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ i in F, 0 < f.endpoint (B i) ∨ 0 < g.endpoint (revZ (B i)) := by
  rcases hm with ⟨rfl,hm⟩|⟨rfl,rfl⟩
  · obtain ⟨X,hx,he⟩ := fixed_center f.exit.scale (a := a) (k := -1) (β := β) (γ := γ) ht hs hm
    have hb := balanced f.exit.scale hx (he.mono fun _ hi => hi.2.1)
      (he.mono fun _ hi => hi.2.2.1.simple)
    filter_upwards [hb.polar f g,he] with i hi ⟨hh,_,_,hp⟩
    rw [← hh]
    by_contra! hu
    exact (hi.2 hu.1 hu.2).not_ge hp.le
  let p : Settings := ((0,a),(-1,β),(1,0))
  have hp : 0 < f.endpoint (0,p,0) := by
    rw [end_value (p := p) rfl rfl f]
    simp [leading,p,Settings.m,Settings.g]
  exact (ht.eventually ((Shot.endpoint_c (p := p) rfl rfl f).continuousAt.eventually
    (lt_mem_nhds hp))).mono fun _ hi => Or.inl hi

end CrossZero.Cusp
