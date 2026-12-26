module

public import CrossZero.TripleCornerCover

@[expose] public section

/-! Positivity of the comparison derivative persists at all
higher open turns of every nearby field. The proof uses only
continuity of the forward labels, including at k = 0. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}
open Corner
open Peak (atTime)
variable {g : Corner.Pair w c v}

lemma corner_rising (g : Corner.Pair w c v)
    (hr : 0 < z.1) (hm : 0 < (zoom z).1.m)
    (hs : ∀ᶠ y in 𝓝 z, StrictAntiOn (field c y).revG (Icc 0 (1/4)) ∧
      Ready g.r g.d g.κ g.a (zoom y).1 ∧ Corner.H c ((zoom y).1,g.e.τ (zoom y).1) = 0)
    (hc : ContinuousAt g.e.edge (zoom z).1)
    (hd : ∀ᶠ y in 𝓝 (edgeAt g z), g.valid y →
      0 < deriv ((field c y).D 1) (g.Q (zoom y))) :
    ∀ᶠ t in 𝓝[>] (g.e.edge (zoom z).1),
      4 < g.level z t → g.r.Live g.d g.κ g.a ((zoom z).1,t) →
        Rising (field c z) (g.level z t) := by
  let X (y : Zoom) := (zoom y).1
  let e := g.e.edge (X z)
  have hx : ContinuousAt X z := (zoom_c (s := 1)).continuous.continuousAt.fst
  have he := hc.comp (f := X) hx
  have hh := hs.self_of_nhds.2.1
  obtain ⟨l,hl,r,hr',hi⟩ := sample_near (t := e) rfl hd
  obtain ⟨m,hm₁,hm₂⟩ := exists_between (lt_min hr' hh.low)
  obtain ⟨hmr,hmκ⟩ := lt_min_iff.mp hm₂
  have h₁ : ContinuousAt (edgeAt g) z :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk he)
  filter_upwards [Ioo_mem_nhdsGT hm₁] with t ht ht' hv
  let T := g.level z t
  have hT : 0 < T := lt_trans (by norm_num) ht'
  have h₂ := (invQ_c g.scale hm hT).comp (f := X) hx
  have hf : invQ c (X z) T = g.r.turn g.d g.κ g.a (X z,t) :=
    invQ_turn g.scale hm _
  have ha : invQ c (X z) T ∈ Ioo e g.a := hf.symm ▸ (hh.solve hv).1
  have h₃ : g.r.tag g.d (X z,invQ c (X z) T) < g.κ*g.d.E (X z,m) := by
    rw [hf,(hh.solve hv).2]
    exact mul_lt_mul_of_pos_left (hh.inc (Ioo_subset_Icc_self hv.1) ⟨hm₁.le,hmκ.le⟩ ht.2) g.hp
  have ht₁ : ContinuousAt (fun y => g.r.tag g.d (X y,invQ c (X y) T)) z :=
    (g.r.tag_c g.d).continuous.continuousAt.comp (f := fun y => (X y,invQ c (X y) T))
      (hx.prodMk h₂)
  have ht₂ : ContinuousAt (fun y => g.κ*g.d.E (X y,m)) z :=
    continuousAt_const.mul (g.d.smooth.continuous.continuousAt.comp (f := fun y => (X y,m))
      (hx.prodMk continuousAt_const))
  apply rising_near g.scale hr hm
  filter_upwards [hs,h₁.eventually hi,he.eventually (Ioo_mem_nhds hl hm₁),
    he.eventually_lt h₂ ha.1,h₂.eventually (gt_mem_nhds ha.2),ht₁.eventually_lt ht₂ h₃,
    hx.fst.fst.eventually (lt_mem_nhds hm),continuousAt_fst.eventually (lt_mem_nhds hr)]
    with y ⟨hS,hR,hH⟩ hy hy₁ hy₂ hy₃ hy₄ hmy hry Q hu ho
  rw [← actual_zoom] at hS
  have hq := ho.1
  rw [← actual_zoom] at hq
  obtain ⟨u,hw,hw'⟩ := corner_cover g hR hmy hS hH ⟨hy₁.2,hmκ⟩ ht' ⟨hy₂,hy₃⟩ hy₄ hu hq
  rw [← hw'] at ho ⊢
  exact hy u ⟨hy₁.1.le.trans hw.1.le,hw.2.le.trans hmr.le⟩ ⟨⟨hry,hmy,hw.1⟩,ho⟩

end CrossZero.Realization
