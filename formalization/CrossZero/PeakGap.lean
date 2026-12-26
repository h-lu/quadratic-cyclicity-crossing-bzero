module

public import CrossZero.PeakDifference

@[expose] public section

/-! For opposite time orientations the two eigenvalues interchange
with a minus sign. This yields the exact coefficient of logarithmic height. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

def multiplier (p : Settings) :=
  (lastD f.u.f (p,0) - lastD f.u.g (p,0))/f.e.H (p,0)

lemma multiplier_c : ContDiffAt ℝ 15 f.multiplier (ref a) := by
  have hx : ContDiffAt ℝ 15 (fun p : Settings => (p,(0:ℝ))) (ref a) := by fun_prop
  exact (((lastD_smooth (n := 15) f.u.right.smooth).sub
    (lastD_smooth (n := 15) f.u.left.smooth)).div (f.e.smooth_all.1.of_le (by norm_num))
      (by simp)).comp _ (f := fun p => (p,0)) hx

lemma multiplier₀ : f.multiplier (ref a) = pos a+pos (-a) := by
  rw [multiplier,f.u.right.slope,f.u.left.slope,f.e.H_ref,div_one,sub_neg_eq_add]

end Shot

private lemma algebra {l u r v A H : ℝ}
    (hl : 0 < l) (hu : u < 0) (hr : 0 < r)
    (he : l+u = A) (he' : r+v = -A) (hh : l*u = -H) (hh' : r*v = -H) :
    1 + -v/r - (1 + -u/l) = A*((l-u)/H) := by
  have hn : l+r ≠ 0 := (add_pos hl hr).ne'
  have h : r+u = 0 := mul_left_cancel₀ hn (by
    rw [mul_zero]
    linear_combination r*he+r*he'+hh-hh')
  have e₁ : v = -l := by linarith
  have e₂ : r = -u := by linarith
  rw [e₁,e₂,← he,show H = -(l*u) by linarith]
  have h₁ := hu.ne
  field_simp [h₁]
  ring

lemma gap_exact (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ p in 𝓝 (ref a), gap f g p = drag c p (f.e.E p)*f.multiplier p := by
  have ht : Tendsto Settings.flip (𝓝 (ref a)) (𝓝 (ref (-a))) := by
    simpa using (Settings.flip_c (n := 1)).continuous.tendsto (ref a)
  filter_upwards [f.u.eigen,f.u.spectrum,ht.eventually g.u.eigen,ht.eventually g.u.spectrum,
    f.e.reflect g.e] with p hf hs hg hr he
  have he₁ : g.e.A (p.flip,0) = -f.e.A (p,0) := by simp [Cap.A,Cap.height,he]
  have he₂ : g.e.H (p.flip,0) = f.e.H (p,0) := by simp [Cap.H,Cap.height,he]
  rw [he₁,he₂] at hr
  rw [gap,Frame.expo,Frame.expo,hg,hf]
  have h₀ : drag c p (f.e.E p) = f.e.A (p,0) := by simp [Cap.A,Cap.height]
  rw [h₀]
  exact algebra hs.1 hs.2.1 hr.1 hs.2.2.1 hr.2.2.1 hs.2.2.2 hr.2.2.2

end CrossZero.UpperArc.Peak
