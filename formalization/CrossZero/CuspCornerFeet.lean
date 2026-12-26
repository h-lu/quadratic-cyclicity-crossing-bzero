module

public import CrossZero.CuspCornerPositive

@[expose] public section

/-! From the signed values at the moving edge to open bottom
passages, using the strict increase of both true feet. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

def leftFoot (h : Pair W c v) (z : Zoom) := h.L ((zoom z).1,h.edgeTime z)
def rightFoot (h : Pair W c v) (z : Zoom) := h.g.R ((zoom z).1,0)

structure CornerFeet (h : Pair W c v) (z : Zoom) : Prop where
  gentle : Gentle b c (zoom z).1
  pos : 0 < h.edgeTime z → 0 < leftFoot h z
  other : 0 < rightFoot h z
  range : 0 < h.edgeTime z → (zoom z).1.m*leftFoot h z < 1
  left : 0 < h.edgeTime z → 0 < h.edgeValue z → 0 < b.speedIn c ((zoom z).1,leftFoot h z)
  stop : 0 < h.edgeTime z → h.edgeValue z = 0 → b.speedIn c ((zoom z).1,leftFoot h z) = 0
  right : 0 < h.ρ z → 0 < b.speedIn c ((zoom z).1.flip,rightFoot h z)
  margins : ∀ᶠ x in 𝓝 (zoom z), h.live x →
    h.L (x.1,h.e.edge x.1) < h.L x ∧ h.g.R (x.1,0) < h.R x

lemma corner_feet (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < z.2.1.m → CornerFeet h z := by
  have ht := Pair.zoom_t hd hk ha
  have hu := ht.fst_nhds.prodMk_nhds (h.e.near.comp ht.fst_nhds)
  have hv := ht.fst_nhds.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))
  have hl : Tendsto (fun z => (z.1,z.2.1,leftFoot h z)) (𝓝 ((0:ℝ),p,(0:ℝ))) (𝓝 (0,p,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds
      (h.L_t.comp hu))
  have hg : Tendsto (rightFoot h) (𝓝 ((0:ℝ),p,(0:ℝ))) (𝓝 1) := by
    rw [← h.g.value];exact h.g.smooth.continuousAt.tendsto.comp hv
  have hr : Tendsto (fun z => (z.1,z.2.1.flip,rightFoot h z)) (𝓝 ((0:ℝ),p,(0:ℝ)))
      (𝓝 (0,p.flip,1)) :=
    continuousAt_fst.tendsto.prodMk_nhds
      ((revZ_c (s := 1)).continuous.continuousAt.snd.fst.tendsto.prodMk_nhds hg)
  have hs : Station W c v p.a p.k := by rw [ha,hk];exact h.left
  have hs' : Station W c v p.flip.a p.flip.k := by simp [ha,hk];exact h.right
  filter_upwards [ht.fst_nhds.eventually (gentle_near b h.scale 1 0),
    hl.eventually (inlet_sign hs hd le_rfl),
    hr.eventually (inlet_sign hs' (by simp [hd]) zero_le_one),
    hu.eventually (h.f.smooth.continuousAt.eventually (lt_mem_nhds h.f.positive)),
    hg.eventually (lt_mem_nhds one_pos),ht.eventually (eventually_eventually_nhds.mpr h.margins)]
    with z hc hl' hr' hf hh he hp hm
  have hi (ht : 0 < h.edgeTime z) : 0 < leftFoot h z := mul_pos ht hf
  have hj (ht : 0 < h.edgeTime z) := hl' hp hm (hi ht)
  have hr'' := (hr' hp hm hh).1
  change 0 < h.ρ z ↔ 0 < b.speedIn c (zoom (z.1,z.2.1.flip,rightFoot h z)) at hr''
  rw [show zoom (z.1,z.2.1.flip,rightFoot h z) =
    ((zoom z).1.flip,rightFoot h z) from congrArg (fun x : Foot => (x.1,rightFoot h z))
      (revZ_zoom z)] at hr''
  refine ⟨hc (mul_pos hp hm),hi,hh,?_,fun ht => (hj ht).1.mp,
    fun ht => (hj ht).2.1.mp,hr''.mp,he⟩
  intro ht
  have hq := (hj ht).2.2
  rw [largeEntry_eq] at hq
  exact hq

end CrossZero.Cusp
