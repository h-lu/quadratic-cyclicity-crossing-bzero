module

public import CrossZero.CuspCornerSlope

@[expose] public section

/-! Continuous factors after division at the signed root. Their
limits are taken on both lower scales, also when the lower scale is
larger than the upper one. -/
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

lemma corner_secant (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 7 (h.leftSlope h.edgeTime) (0,p,0) := by
  let o : Zoom := (0,p,0)
  have hc : ContDiffAt ℝ 8 h.edgeTime o := by
    have ht := h.e.smooth
    rw [show origin = (zoom o).1 from congrArg Prod.fst
      (Pair.face (t := 0) hd hk ha).symm] at ht
    exact (ht.of_le (by norm_num : (8:ℕ∞ω) ≤ 19)).comp _ (f := fun z => (zoom z).1)
      zoom_c.fst.contDiffAt
  have he : h.edgeTime o = 0 := by
    rw [Pair.edgeTime,show zoom o = tip from Pair.face hd hk ha];exact h.e.ref
  let f := fun x : Zoom × ℝ => atTime x.1 (h.edgeTime x.1+x.2)
  have hf : ContDiffAt ℝ 8 f (o,0) :=
    Peak.atTime_c.contDiffAt.comp _ (f := fun x : Zoom × ℝ => (x.1,h.edgeTime x.1+x.2))
      (contDiffAt_fst.prodMk ((hc.comp (o,0) (f := @Prod.fst Zoom ℝ)
        contDiffAt_fst).add contDiffAt_snd))
  have hp : ContDiffAt ℝ 8 h.pl (f (o,0)) := by
    rw [show f (o,0) = o by simp only [f,he,zero_add];rfl];exact h.pl_c hd hk ha
  have hh := Fiber.divide_smooth_zero (n := 6) (p := o) (f := h.leftFrom h.edgeTime) (hp.comp _ hf)
  rw [← show (o,o.2.2-h.edgeTime o) = (o,(0:ℝ)) by rw [he,_root_.sub_zero]] at hh
  exact hh.comp _ (f := fun z => (z,z.2.2-h.edgeTime z))
    (contDiffAt_id.prodMk (contDiffAt_snd.snd.sub (hc.of_le (by norm_num))))

lemma corner_gain (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 7 (cornerGain h) (0,p,0) ∧ 0 < cornerGain h (0,p,0) ∧
      ContDiffAt ℝ 7 (cornerPrice h) (0,p,0) ∧ ContDiffAt ℝ 7 (cornerSurplus h) (0,p,0) := by
  have hs := corner_secant h hd hk ha
  have hr := (h.pr_c hd hk ha).of_le (by norm_num : (7:ℕ∞ω) ≤ 8)
  have hc : ContDiffAt ℝ 7 (cornerGain h) (0,p,0) :=
    ((Pair.pull hd hk ha h.V_c).of_le (by norm_num)).sub
      (((scaleD_c c).contDiffAt.mul hs).mul ((Pair.pull hd hk ha h.E_c).of_le (by norm_num)))
  refine ⟨hc,?_,(((Pair.pull hd hk ha h.rateM_c).of_le (by norm_num)).mul hs).mul hr,
    (hc.mul hr).sub (((Pair.pull hd hk ha h.rrate_c).of_le (by norm_num)).mul hs)⟩
  rw [cornerGain,show zoom (0,p,0) = tip from Pair.face hd hk ha,h.V0]
  simp [scaleD]

end CrossZero.Cusp
