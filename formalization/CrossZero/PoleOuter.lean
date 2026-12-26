module

public import CrossZero.PoleBounded
public import CrossZero.EscapeOuter

@[expose] public section

/-! At the larger slow scale the endpoint is nonzero and
the signed derivative is already strict throughout the open domain. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
namespace Escape
open Equator
variable {N J : ℕ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {l : ℝ}
variable (s : Escape F P h u a 1)
variable (f : Leg w c v a) (g : Pole.Shot w c v (-a) l J)
open Peak (family Inside sampled)

lemma outer_comparison (β : ℝ) :
    ∀ᶠ z in 𝓝 (((0:ℝ),((0,a),(1,β),(1,0)),0) : Zoom), Pole.comparison f g z < 0 := by
  let p : Settings := ((0,a),(1,β),(1,0))
  have hd : p.flip.δ = 0 := neg_zero
  have he := (Pole.Shot.endpoint_c hd rfl g).comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have hp := (Pole.Shot.powZ_c hd rfl g).comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have hc := he.continuousAt.neg.add (hp.continuousAt.mul (Pole.mixed_c (p := p) f g rfl rfl rfl).continuousAt)
  exact hc.eventually (gt_mem_nhds ((Pole.outer (p := p) f g rfl rfl rfl rfl rfl).trans_lt
    (neg_neg_of_pos one_pos)))

include s

lemma pole_cut (ha : 2 < a) (hv : ∀ᶠ i in F, (P i).passes (u i)) :
    ∃ t > 0, ∀ᶠ i in F, (P i).passes (cut h t i) := by
  obtain ⟨M,_,b,w,he⟩ := Pole.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,l,⟨g⟩⟩ := hJ.exists
  obtain ⟨ε,hε,hh⟩ := s.pole_span f g
  refine ⟨ε^J,pow_pos hε J,?_⟩
  filter_upwards [hh,hv,(s.rootTime_t g.power).eventually (gt_mem_nhds hε)] with i hi ht hu
  exact (hi ht _ (right_mem_Icc.mpr hu.le)).passes

theorem pole_outer (q : FarScale F P h L β) (ha : 2 < a)
    (hv : ∀ᶠ i in F, (P i).passes (u i)) : ∀ᶠ i in F, (P i).directed (u i) := by
  obtain ⟨M,_,b,w,he⟩ := Pole.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,l,⟨g⟩⟩ := hJ.exists
  have hf := f.station.exit.scale
  let Z := family c L h P
  have hZ : Peak.Represents F P h c Z := Peak.represents hf q.pos
  have ht : Tendsto Z F (𝓝 (((0:ℝ),((0,a),(1,β),(1,0)),0) : Zoom)) :=
    s.scale_limit c q.small q.ratio q.slow (tendsto_const_nhds.congr' (q.unit.mono fun _ hi => hi.symm))
  have h₁ := s.pole_sign f g hZ ht rfl rfl rfl
  have h₂ := (Peak.sampled_lim ht).eventually (outer_comparison f g β)
  have h₃ : Tendsto (fun i => (i,rootTime J h u i)) F (Inside F) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨s.rootTime_t g.power,
      (s.radius_end g.power).mono fun _ hi => hi.1⟩)
  filter_upwards [hv,s.pole_opens ha,s.radius_end g.power,h₃.eventually h₁,h₃.eventually h₂,
    s.far_phase zero_le_one q,s.pos,s.tilt.eventually (lt_mem_nhds (zero_lt_two.trans ha))]
    with i hv ho ht hi hh hb hp hα
  obtain ⟨d,hd,he⟩ := hi (by rw [ht.2];exact ho.mp hv)
  have hm : deriv ((P i).D 1) (u i) < 0 := by
    rw [← ht.2,he];exact mul_neg_of_pos_of_neg hd hh
  exact mul_neg_of_pos_of_neg (mul_pos ((div_pos_iff_of_pos_right hp).mp hα) (sub_pos.mpr hb)) hm

end Escape
end CrossZero.UpperArc
