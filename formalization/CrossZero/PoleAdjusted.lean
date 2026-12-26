module

public import CrossZero.PoleDivision
public import CrossZero.PeakFibre

@[expose] public section

/-! After absorbing drift, E has two coefficients independent of
the time variable. Only the coefficients of V vary with the turn. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}
open Center Fiber
open Peak (atTime adjustTime Inside)
variable {G A m n : ℝ}

abbrev Input := Data × Plane
abbrev Args := Input × ℝ
def base (a G A : ℝ) : Input := (seed a G A,0)
def start (a G A : ℝ) : Args := (base a G A,0)
def sample (y : Args) : Input := (adjustTime y.1.1 y.2,y.1.2)
def U (R : Data → ℝ) (z : Input) := lin R z.1 + z.2.1*divide R z.1
def V (R : Data → ℝ) (z : Input) := quad R z.1 + z.2.2*divide R z.1
def Small (z : Input) := z.1.2 = z.1.1.2*z.2.1+z.1.1.1.2*z.2.2
def W (z : Args) := g.powZ (revZ (chartZ c (sample z).1))

@[fun_prop] lemma sample_c {q : ℕ∞ω} : ContDiff ℝ q sample := by
  unfold sample adjustTime;fun_prop

lemma parts (R : Data → ℝ) {y : Input} (hd : Small y) (hr : rest R y.1 = 0) :
    R y.1 = y.1.1.2 * U R y + y.1.1.1.2 * V R y := by
  rw [split_axes R,hr,show y.1.2 = _ from hd,U,V]
  ring

lemma Affine.uv {R : Data → ℝ} (h : Affine R a m n) (G A : ℝ) :
    ContDiffAt ℝ 5 (U R) (base a G A) ∧ ContDiffAt ℝ 5 (V R) (base a G A) ∧
    U R (base a G A) = m ∧ V R (base a G A) = n := by
  obtain ⟨hl,hq,hd⟩ := h.smooth G A
  have hh := hd.comp (base a G A) (f := @Prod.fst Data Plane) contDiffAt_fst
  exact ⟨(hl.comp (base a G A) (f := Prod.fst) contDiffAt_fst).add (contDiffAt_snd.fst.mul hh),
    (hq.comp (base a G A) (f := Prod.fst) contDiffAt_fst).add (contDiffAt_snd.snd.mul hh),
    by simp [U,base,h.lin0],by simp [V,base,h.quad0]⟩

lemma W_c (G A : ℝ) : ContDiffAt ℝ 5 (W g) (start a G A) ∧ W g (start a G A) = 0 := by
  let p := Center.profile a 1 G A
  have hi : ContDiffAt ℝ 5 (fun y : Args => revZ (chartZ c (sample y).1)) (start a G A) :=
    revZ_c.contDiffAt.comp (start a G A) (f := fun y => chartZ c (sample y).1)
      ((chartZ_c c a 1 0 G A 5).comp (start a G A) (f := fun y => (sample y).1) sample_c.contDiffAt.fst)
  have hv : revZ (chartZ c (sample (start a G A)).1) = (0,p.flip,0) := by
    change revZ (chartZ c (origin a 1 0 G A,0)) = _
    rw [chartZ_origin];rfl
  have hp : p.flip.δ = 0 := by rw [Settings.flip_δ];exact neg_zero
  have hs := Shot.powZ_c (p := p.flip) hp rfl g
  rw [← hv] at hs
  refine ⟨(hs.of_le (by norm_num)).comp _ (f := fun y => revZ (chartZ c (sample y).1)) hi,?_⟩
  rw [W,hv,Shot.powZ,Shot.zoom0 hp rfl]
  exact (Branch.weight_c g.order).2

lemma rest_E (G A : ℝ) :
    ∀ᶠ y in 𝓝 (start a G A), 0 < rad y.1.1.1 → rest (E₀ g) y.1.1 = 0 := by
  have ht : Tendsto (fun y : Args => Peak.reverse y.1.1.1.1.1) (𝓝 (start a G A))
      (𝓝 (basePt 1 0,-a)) := by
    have hh : Continuous (fun y : Args => Peak.reverse y.1.1.1.1.1) := by unfold Peak.reverse;fun_prop
    exact hh.continuousAt
  filter_upwards [ht.eventually g.endpoint_zero] with y hy hr
  change g.endpoint (revZ (Peak.onAxis c y.1.1.1.1.1)) = 0
  rw [Peak.rev_onAxis];exact hy hr

lemma rest_V (G A : ℝ) :
    ∀ᶠ y in 𝓝 (start a G A), 0 < rad y.1.1.1 → 0 < y.2 → rest (V₀ f g) (sample y).1 = 0 := by
  have ht : Tendsto (fun y : Args => (sample y).1.1.1.1) (𝓝 (start a G A))
      (𝓝 (basePt 1 0,a)) := (sample_c (q := 1)).continuous.continuousAt.fst.fst.fst.fst
  filter_upwards [ht.eventually (mixed_zero f g)] with y hy hr hs
  exact hy ⟨hr,hs⟩

end CrossZero.UpperArc.Pole
