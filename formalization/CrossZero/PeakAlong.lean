module

public import CrossZero.PeakOuter

@[expose] public section

/-! Differentiate along translated entrances while keeping the field
and the normal coordinate fixed. The original open interval contains
all the translated intervals. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


namespace Shot
variable (f : Shot w c v a J)

def moved (z : Zoom) (t : ℝ) := atTime z (f.L (zoom z)+t)
def capAt (z : Zoom) (t : ℝ) := capacity w c v (f.moved z t)
def costAt (z : Zoom) (t : ℝ) := w.costSlope c v (f.moved z t)

@[simp] lemma moved_zero (z : Zoom) : f.moved z 0 = f.Y z := by simp [moved,atTime,Y]
@[simp] lemma capAt_zero (z : Zoom) : f.capAt z 0 = f.L (zoom z)*f.reduced z := by
  rw [capAt,moved_zero];rfl
@[simp] lemma costAt_zero (z : Zoom) : f.costAt z 0 = f.slopeAction (scaleD c z) (zoom z) := by
  rw [costAt,moved_zero];rfl

lemma moved_t (j : Shot w c v p.a J) (hd : p.δ = 0) (hk : p.k = -1)
    (hz : Tendsto Z F (𝓝 (0,p,0))) (ht : Tendsto Y F (𝓝 y)) :
    Tendsto (fun i => j.moved (Z i) (Y i)) F (𝓝 (0,p,pos (-p.a)+y)) := by
  have hh := (zoom_c (s := 1)).continuous.continuousAt.tendsto.comp hz
  rw [zoom0 hd hk] at hh
  have he := j.L_c.continuousAt.tendsto.comp hh
  rw [j.L₀] at he
  exact hz.fst_nhds.prodMk_nhds (hz.snd_nhds.fst_nhds.prodMk_nhds (he.add ht))

def capSlope (w : Weight b (N+1)) (c v : ℝ) (z : Zoom) :=
  deriv (fun t => capacity w c v (atTime z t)) z.2.2

lemma capSlope_c {z : Zoom} (h : ContDiffAt ℝ 2 (capacity w c v) z) :
    ContinuousAt (capSlope w c v) z := by
  have he : ContDiffAt ℝ 2 (fun x : Zoom × ℝ => capacity w c v (atTime x.1 x.2))
      (z,z.2.2) := h.comp (z,z.2.2) (f := fun x : Zoom × ℝ => atTime x.1 x.2) atTime_c.contDiffAt
  exact (lastD_smooth (n := 1) he).continuousAt.comp
    (f := fun z : Zoom => (z,z.2.2)) (continuousAt_id.prodMk continuousAt_snd.snd)

lemma cap_deriv {t : ℝ} (h : ContDiffAt ℝ 2 (capacity w c v) (f.moved z t)) :
    HasDerivAt (f.capAt z) (capSlope w c v (f.moved z t)) t := by
  have he : ContDiffAt ℝ 2 (fun x : Zoom × ℝ => capacity w c v (atTime x.1 x.2))
      (z,f.L (zoom z)+t) := h.comp (z,f.L (zoom z)+t) (f := fun x : Zoom × ℝ => atTime x.1 x.2) atTime_c.contDiffAt
  have hh := (lastD_eq (n := 1) he).comp t ((hasDerivAt_id' t).const_add (f.L (zoom z)))
  rw [mul_one] at hh
  exact hh

lemma cost_deriv {t : ℝ} (hr : 0 < z.1) (h : f.Live (zoom z)) (ht : 0 ≤ t)
    (hi : (zoom z).1.m*(f.L (zoom z)+t) < 1)
    (hv : w.Regular c (fixedV v) (zoom (f.moved z t)))
    (hu : 0 < w.denominator c (fixedV v) (zoom (f.moved z t))) :
    0 < f.capAt z t ∧ HasDerivAt (f.costAt z) (-1/f.capAt z t) t := by
  let q := (zoom z).1
  let s := f.L (zoom z)+t
  let P := w.J c (scaleD c z) (fixedV v)
  have hm : 0 < q.m := h.good.valid.ready.ratio
  have hs : 0 < s := add_pos_of_pos_of_nonneg h.good.sign ht
  have hh : q.m*s ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hm hs,hi⟩
  have ha : allowed b c q (q.m*s) 1 := fun x hx => h.openAt x
    ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hm.le).trans hx.1,hx.2⟩
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) _
  obtain ⟨_,hj,hp⟩ := h.good.valid.oriented hd hh hv hu ha
  have he : f.capAt z t = s*w.reciprocal c (scaleD c z) (fixedV v) (q,s) := by
    exact congrArg (s * ·) (w.reduced_eq (fixedV v) f.exit.scale hr z.2.1 hs.le)
  have hn : lastD P (q,s) ≠ 0 := (neg_of_mul_neg_right hj hs.le).ne
  have hd' : HasDerivAt (fun y => P (q,y)) (lastD P (q,s)) s :=
    (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  have he' := hd'.comp_of_eq t ((hasDerivAt_id' t).const_add (f.L (zoom z))) rfl
  refine ⟨he.trans_gt (mul_pos hs hp),he'.congr_deriv ?_⟩
  rw [he,h.good.valid.reciprocal_eq (scaleD c z) hh hv ha]
  change lastD P (q,s)*1 = -1/(s*(-1/(s*lastD P (q,s))))
  field_simp

end Shot
end CrossZero.UpperArc.Peak
