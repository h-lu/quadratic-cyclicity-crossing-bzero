module

public import CrossZero.PeakSlowBound

@[expose] public section

/-! At the larger bottom scale the leading signed difference of
the actions per unit slow coefficient is a negative angle density. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


def leftY (f : Shot w c v a J) (z : Zoom) := f.L (zoom z)
def rightY (g : Shot w c v a J) (z : Zoom) := g.L (swap (zoom z))
def correction (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  logRatio c z.1 (leftY f z) (rightY g z)
def costDiff (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  w.costSlope c v (atTime (revZ z) (rightY g z)) - w.costSlope c v (atTime z (leftY f z))

lemma costDiff_eq (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (u : ℝ) :
    originCost f g z u = costDiff f g z/u := by
  rw [originCost,normalizedCost,Shot.costAt,Shot.costAt,Shot.moved,Shot.moved,
    add_zero,add_zero,revZ_zoom]
  rfl

lemma Shot.far_data (j : Shot w c v p.a J) (hM : Fits M p.a (-1)) (hk : p.k = -1)
    (h : Far p) : w.LargeAt c v j.ε p 1 := by
  have he : Exit b c (atLimit p.a p.k) := by rw [hk];exact j.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [hk];exact j.norm
  have hv : ∀ᶠ q in 𝓝 (atLimit p.a p.k), 0 < q.m → w.Valid c q j.ε := by rw [hk];exact j.valid
  obtain ⟨hl,hr⟩ := w.large_smooth (Nat.succ_pos _) (Nat.succ_pos _) h.1 h.2.2.1 h.2.1
    h.2.2.2 zero_le_one he hn (V := fixedV v) j.level.1 contDiffAt_const
  exact ⟨hl,hr,w.large_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 (by rw [hk];exact hM.2.1) h.2.2.1 h.1 h.2.2.2 zero_le_one he hn hv j.level⟩

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma correction_limit (hm : Match i₀ i₁) :
    Tendsto (fun i => correction i₀ i₁ (Z i)/ρ i) F (𝓝 0) := by
  have hl := s.relative ((i₀.L_c.log i₀.Lp.ne').of_le (by norm_num))
  have hh := (((scaleD_c (s := 1) c).continuous.continuousAt.tendsto.comp s.lim).sub_const 1).mul hl
  rw [mul_zero] at hh
  obtain ⟨h₁,h₂,_⟩ := s.feet hm
  apply hh.congr'
  filter_upwards [h₁.eventually (lt_mem_nhds one_pos),h₂.eventually (lt_mem_nhds one_pos)]
    with i hi hj
  rw [correction,logRatio,leftY,rightY,Real.log_div hj.ne' hi.ne',← hm.L_eq s.axis,mul_div_assoc]
  rfl

lemma slowB : p.b = β := (congrArg Settings.b s.slowP_eq).symm

omit s [NeBot F] in
lemma face_far (w : Weight b (N+1)) (c v : ℝ) (h : Far p) {t : ℝ} (ht : |t| < 2) :
    w.largeSlope c (fixedV v) (0,(slowP p t).flip,1) -
      w.largeSlope c (fixedV v) (0,slowP p t,1) = t*(-Real.pi/Real.sqrt (4-t^2)) := by
  have hx : (slowP p t).m = 0 := h.1
  have hy : (slowP p t).g = 1 := h.2.1
  have hz : |(slowP p t).flip.b| < 2 := by rw [Settings.flip_b,abs_neg];exact ht
  rw [w.largeSlope_zero c _ (p := (slowP p t).flip) hx,w.largeSlope_zero c _ hx,
    angle_sub (p := (slowP p t).flip) hy hz hy (by simp)]
  change angular (-t) = _
  exact Far.unit_angle ht

lemma angle_limit (hm : Match i₀ i₁) (h : Far p) (hM : Fits M p.a (-1)) :
    Tendsto (fun i => (w.largeSlope c (fixedV v) (atTime (revZ (Z i)) (rightY i₁ (Z i))) -
      w.largeSlope c (fixedV v) (atTime (Z i) (leftY i₀ (Z i))))/ρ i)
      F (𝓝 (-Real.pi/Real.sqrt (4-β^2))) := by
  have hl := (i₀.far_data hM s.force h).2.1
  have hr := (Shot.far_data (p := p.flip) i₁ hM.neg s.force h.flip).2.1
  obtain ⟨h₁,_,h₃⟩ := s.feet hm
  have hb : |β| < 2 := by rw [← s.slowB];exact h.2.2.2
  have hc : ContinuousAt (fun t : ℝ => -Real.pi/Real.sqrt (4-t^2)) β := by
    fun_prop (disch := exact (Real.sqrt_pos_of_pos (Horizontal.gap_pos hb)).ne')
  unfold leftY rightY
  have he : ∀ᶠ t in 𝓝 β,
      w.largeSlope c (fixedV v) (0,(slowP p t).flip,1) -
        w.largeSlope c (fixedV v) (0,slowP p t,1) = t*(-Real.pi/Real.sqrt (4-t^2)) :=
    (continuousAt_id.abs.eventually (gt_mem_nhds hb)).mono fun _ ht => face_far w c v h ht
  exact s.translate (D := w.largeSlope c (fixedV v)) (C := fun t => -Real.pi/Real.sqrt (4-t^2)) h₁ h₃ (hl.of_le (by norm_num)) (hr.of_le (by norm_num)) hc he

end Dominant
end CrossZero.UpperArc.Peak
