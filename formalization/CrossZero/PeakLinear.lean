module

public import CrossZero.PeakFace

@[expose] public section

/-! The signed endpoints as linear combinations of A,G,δ.
The coefficients of G are both close to one even if a tends to zero. -/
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

open Fiber

def Direct (R : Data → ℝ) (p : Axes) (l : ℝ) :=
  ∃ P Q W : Data → ℝ, ContinuousAt P (p,0) ∧ ContinuousAt Q (p,0) ∧ ContinuousAt W (p,0) ∧
    P (p,0) = l ∧ Q (p,0) = 1 ∧
    ∀ᶠ x in 𝓝 (p,(0:ℝ)), 0 < rad x.1 → R x = x.1.2*P x+x.1.1.2*Q x+x.2*W x

def OnAxis (R : Data → ℝ) (a : ℝ) :=
  ∀ᶠ x : Slice in 𝓝 (basePt (-1) 0,a), x.1 ∈ cone → R (((x,0),0),0) = 0

lemma direct {R : Data → ℝ} {U : Axes → ℝ}
    (hc : ∀ G A : ℝ, ContDiffAt ℝ 8 R (origin a (-1) 0 G A,0))
    (hz : OnAxis R a)
    (hf : ∀ G A : ℝ, ∀ᶠ x in 𝓝 (origin a (-1) 0 G A), R (face x,0) = x.1.2 + U x*x.2)
    (hu : ContinuousAt U (origin a (-1) 0 G A)) :
    Direct R (origin a (-1) 0 G A) (U (origin a (-1) 0 G A)) := by
  let p := origin a (-1) 0 G A
  let L := radial (slice R)
  have hL (G A : ℝ) : ContDiffAt ℝ 3 L (origin a (-1) 0 G A) :=
    radial_c (((hc G A).of_le (by norm_num : (4:ℕ∞ω) ≤ 8)).comp _ (f := fun x => (x,0))
      (contDiffAt_id.prodMk contDiffAt_const))
  let H (x : Defect.Two Triple) := L (x,0)
  have hH (G : ℝ) : ContDiffAt ℝ 3 H ((basePt (-1) 0,a),G) :=
    (hL G 0).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hd := divide_smooth (n := 1) (p := p.1) (t := A) (hL G A) (hL G 0)
  have he := divide_smooth (n := 1) (p := p.1.1) (t := G) (hH G) (hH 0)
  have hw := divide_smooth_zero (n := 6) (p := p) (hc G A)
  have hr := (rad_c (n := 1)).continuous.continuousAt (x := p)
  have ha : ContinuousAt (fun x : Axes => U x+rad x*divide L x) p :=
    hu.add (hr.mul hd.continuousAt)
  have hb : ContinuousAt (fun x : Axes => 1+rad x*divide H x.1) p :=
    continuousAt_const.add (hr.mul (he.continuousAt.comp (x := p) (f := Prod.fst) continuousAt_fst))
  refine ⟨fun x => U x.1+rad x.1*divide L x.1,fun x => 1+rad x.1*divide H x.1.1,divide R,
    ha.comp (x := (p,(0:ℝ))) (f := Prod.fst) continuousAt_fst,
    hb.comp (x := (p,(0:ℝ))) (f := Prod.fst) continuousAt_fst,hw.continuousAt,
    by simp,by simp,?_⟩
  have hv : ∀ᶠ y : Slice in 𝓝 (basePt (-1) 0,a), y.1 ∈ cone → H (y,0) = 0 := by
    have ht : ContinuousAt (fun y : Slice => ((y,(0:ℝ)),(0:ℝ))) (basePt (-1) 0,a) := by fun_prop
    filter_upwards [hz,ht.eventually (hf 0 0)] with y hy hfy h
    apply (mul_eq_zero.mp (show rad ((y,0),0)*L ((y,0),0) = 0 from ?_)).resolve_left
      (show 0 < rad ((y,0),0) from h).ne'
    rw [show L = radial (slice R) from rfl,radial_mul,slice,slice,hy h,hfy]
    simp
  filter_upwards [continuousAt_fst.fst.fst.eventually hv,continuousAt_fst.eventually (hf G A)]
    with x hx hf' hr'
  have h₁ := divide_mul H x.1.1
  rw [hx hr',_root_.sub_zero] at h₁
  have h₂ := divide_mul L x.1
  have h₃ := radial_mul (slice R) x.1
  change rad x.1*L x.1 = R (x.1,0)-R (face x.1,0) at h₃
  rw [hf'] at h₃
  change x.1.1.2*divide H x.1.1 = L (x.1.1,0) at h₁
  rw [divide_mul]
  linear_combination -rad x.1*h₁ - rad x.1*h₂ - h₃

namespace Shot

lemma onAxisL (f : Shot w c v a J) : OnAxis f.endL a := endpoint_zero f

lemma onAxisR (g : Shot w c v (-a) J) : OnAxis g.endR a := by
  have ht : Tendsto reverse (𝓝 (basePt (-1) 0,a)) (𝓝 (basePt (-1) 0,-a)) :=
    continuousAt_fst.prodMk continuousAt_snd.neg
  filter_upwards [ht.eventually (endpoint_zero g)] with x hx hr
  change g.endpoint (revZ (onAxis c x)) = 0
  rw [rev_onAxis];exact hx hr

theorem directL (f : Shot w c v a J) (G A : ℝ) :
    Direct f.endL (origin a (-1) 0 G A) (-pos (-a)) := by
  have h : ∀ G A : ℝ, ∀ᶠ x in 𝓝 (origin a (-1) 0 G A),
      f.endL (face x,0) = x.1.2 + (-f.lineL x)*x.2 := by
    intro G A
    filter_upwards [f.endL_face G A] with x hx
    rw [hx,neg_mul,sub_eq_add_neg]
  simpa only [lineL0] using direct (U := fun x => -f.lineL x) f.endL_c f.onAxisL h
    (f.lineL_c G A).neg

theorem directR (g : Shot w c v (-a) J) (G A : ℝ) :
    Direct g.endR (origin a (-1) 0 G A) (pos a) := by
  simpa only [lineR0] using direct g.endR_c g.onAxisR g.endR_face (g.lineR_c G A)

end Shot
end CrossZero.UpperArc.Peak
