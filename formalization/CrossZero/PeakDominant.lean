module

public import CrossZero.PeakEndPhysical

@[expose] public section

/-! Return the dominant calculation to a physical family. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}


variable {β γ m : ℝ}

def SlowScale (F : Filter ι) (P : ι → Params) (h L : ι → ℝ) (m γ : ℝ) :=
  (m = 1 ∧ ∀ᶠ i in F, h i/L i = 1) ∨
    (m = 0 ∧ γ = 1 ∧ ∀ᶠ i in F, (P i).B/L i^2 = 1)

namespace Limit
variable [NeBot F] (s : Limit F P h u a)
include s

theorem dominant_full
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hk : SlowScale F P h L m γ)
    (hp : ∀ᶠ i in F, 0 < (P i).b/L i)
    (ha : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) ∧ (P i).D 1 (u i) = 0) :
    ∀ᶠ i in F, 0 < deriv ((P i).D 1) (u i) ∧
      (0 < (P i).phaseDefect → Bstar (P i).k < (P i).B) := by
  obtain ⟨M,hM,b,w,he⟩ := pair a 0
  obtain ⟨c,hc,hs⟩ := (he.and ((b.slow (isCompact_closedBall _ _)).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨J,hj⟩ := hc.exists
  obtain ⟨v,f,g,hmatch⟩ := hj.exists
  let p : Settings := ((m,a),(-1,β),(γ,0))
  let ρ (i : ι) := (P i).b/L i
  let Z (i : ι) := atTime (family c L h P i) (clock f h P u i)
  have ht := s.scale_limit c hL hm hb hg
  have hz : Tendsto Z F (𝓝 (0,p,0)) :=
    ht.fst_nhds.prodMk_nhds (ht.snd_nhds.fst_nhds.prodMk_nhds (s.clock_limit f))
  have hρ : Tendsto (fun i => (P i).b/L i/ρ i) F (𝓝 1) :=
    tendsto_const_nhds.congr' (hp.mono fun _ hi => (div_self hi.ne').symm)
  have h₀ : a = 0*β := by
    apply tendsto_nhds_unique s.tilt
    exact (ha.mul hb).congr' (hp.mono fun _ hi => div_mul_cancel₀ _ hi.ne')
  have hr : Dominant F Z ρ p β :=
    ⟨⟨hz,rfl,rfl,h₀,hp,hb,ha,⟨1,hρ⟩,s.drift_ratio hL hl hp ha hρ hd⟩,Eventually.of_forall fun _ => rfl⟩
  have hrep : Represents F P h c (family c L h P) := represents f.exit.scale hl
  have he' : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both f g (zoom (Z i)) ∧
      UpperArc.field c (Z i) = P i ∧ f.top (zoom (Z i)) = u i := by
    filter_upwards [hrep.laws f.exit.scale s.pos,s.endpoint f hrep (hu.mono fun _ hi => hi.1),
      hu,hr.zoom_t.eventually (both_near f g)] with i ⟨h₁,h₂,h₃,_⟩ ⟨h₄,h₅⟩ hh h₆
    have h₇ : f.top (zoom (Z i)) = u i := h₅
    have h₈ : UpperArc.field c (Z i) = P i := h₃
    refine ⟨h₁,(h₆ h₂ h₄).1.mp ?_,h₈,h₇⟩
    rw [actual_zoom,h₈,h₇]
    exact hh.2.1
  have hv := he'.mono fun _ hi => And.intro hi.1 hi.2.1
  have hcost : StrongCost F Z ρ f g := by
    rcases hk with ⟨hk,hh⟩|⟨hk,hg',hh⟩
    · exact hr.bounded_cost hmatch hM hk hh hv
    apply hr.far_cost hmatch hM hs hk hg'
    filter_upwards [hv,hh,s.pos,hl] with i hi hh' hi' hl'
    exact ⟨hi.1,div_pos hi' hl',hh',hi.2⟩
  have hzero : ∀ᶠ i in F, (UpperArc.field c (Z i)).D 1 (f.top (zoom (Z i))) = 0 := by
    filter_upwards [he',hu] with i hi hh
    rw [hi.2.2.1,hi.2.2.2]
    exact hh.2.2
  apply Eventually.and
  · filter_upwards [hr.rising hmatch hcost hv hzero,he'] with i hi hh
    rwa [hh.2.2.1,hh.2.2.2] at hi
  rcases hk with ⟨_,hh⟩|⟨_,_,hh⟩
  · exact s.ends_above f g hL hl hh hb hg hd (hr.ends hmatch hcost hv hzero)
  filter_upwards [s.star_negative,hh,hl] with i hi hb' hl' _
  exact hi.trans ((div_pos_iff_of_pos_right (sq_pos_of_pos hl')).mp (hb'.trans_gt one_pos))

theorem dominant
    (hL : Tendsto L F (𝓝 0)) (hl : ∀ᶠ i in F, 0 < L i)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m))
    (hb : Tendsto (fun i => (P i).b/L i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/L i^2) F (𝓝 γ))
    (hk : SlowScale F P h L m γ)
    (hp : ∀ᶠ i in F, 0 < (P i).b/L i)
    (ha : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i) ∧ (P i).D 1 (u i) = 0) :
    ∀ᶠ i in F, 0 < deriv ((P i).D 1) (u i) := by
  exact (s.dominant_full hL hl hm hb hg hk hp ha hd hu).mono fun _ hi => hi.1

end Limit
end CrossZero.UpperArc.Peak
