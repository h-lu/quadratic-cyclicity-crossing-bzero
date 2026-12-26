module

public import CrossZero.ScaleExpansion
public import CrossZero.OrdinaryComparison

@[expose] public section

/-! Centred variables in the bounded slow scale. The physical
phase defect and the true field are read directly from this chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Center
open Horizontal
variable {a k T G A c : ℝ} {x : Data}

def profile (a k G A : ℝ) : Settings := ((1,a),(k,A-a),(G+k,0))

def front (x : Axes) : Family :=
  (profile x.1.1.2 x.1.1.1.1.2 x.1.2 x.2,x.1.1.1.2)
def view (x : Axes) : Foot := ((front x).1,E (front x).1.k (front x).2)
def chartZ (c : ℝ) (x : Data) :=
  normalized c x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2

@[simp] lemma profile_zero (a k : ℝ) : profile a k 0 0 = data a k := by simp [profile,data]
@[simp] lemma A₀_profile (a k G A : ℝ) : A₀ (profile a k G A) = A := sub_add_cancel _ _
@[simp] lemma C₀_profile (a k G A : ℝ) : C₀ (profile a k G A) = a*G :=
  congrArg (a * ·) (add_sub_cancel_right G k)
@[simp] lemma front_origin (a k T G A : ℝ) : front (origin a k T G A) = (profile a k G A,T) := rfl
@[simp] lemma view_origin (a k T G A : ℝ) : view (origin a k T G A) =
    (profile a k G A,E k T) := rfl
@[simp] lemma chartZ_rad (c : ℝ) (x : Data) : (chartZ c x).1 = rad x.1 := rfl
@[simp] lemma chartZ_m (c : ℝ) (x : Data) : (chartZ c x).2.1.m = 1 := rfl
@[simp] lemma chartZ_d (c : ℝ) (x : Data) : (chartZ c x).2.1.δ = x.2 := rfl

lemma chartZ_face (c : ℝ) (x : Axes) : chartZ c (face x,0) = (0,front x) := by
  simp only [chartZ,face,origin,normalized,normal0];rfl

@[simp] lemma chartZ_origin (c a k T G A : ℝ) :
    chartZ c (origin a k T G A,0) = (0,profile a k G A,T) :=
  chartZ_face c (origin a k T G A)

@[fun_prop] lemma front_c {n : ℕ∞ω} : ContDiff ℝ n front := by
  unfold front profile;fun_prop

lemma chartZ_c (c a k T G A : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (chartZ c) (origin a k T G A,0) := normal_c c k T a G A 0 n

lemma chartZ_limit (c a k T G A : ℝ) :
    Tendsto (chartZ c) (𝓝 (origin a k T G A,(0:ℝ))) (𝓝 ((0:ℝ),profile a k G A,T)) := by
  simpa only [chartZ_origin] using (chartZ_c c a k T G A 0).continuousAt.tendsto

lemma view_c (hr : Regular k T) (a G A : ℝ) : ContinuousAt view (origin a k T G A) := by
  have ht : ContinuousAt (fun x : Axes => (x.1.1.1.1.2,x.1.1.1.2)) (origin a k T G A) := by fun_prop
  exact (front_c (n := 1)).continuous.continuousAt.fst.prodMk
    ((hr.E_c 0).continuousAt.comp_of_eq (f := fun x : Axes => (x.1.1.1.1.2,x.1.1.1.2)) ht rfl)

lemma profile_axis (hr : Regular k T) (a : ℝ) : BothOrd (profile a k 0 0) T := by
  rw [profile_zero]
  have he : (data a k).flip = data (-a) k := by
    simp [Settings.flip,data,Settings.m,Settings.a,Settings.b,Settings.k,Settings.g,Settings.δ]
  exact ⟨axis_ordinary hr a,he.symm ▸ axis_ordinary hr (-a)⟩

lemma chartZ_defect (hc : 0 < c) (a k T G A : ℝ) :
    ∀ᶠ x in 𝓝 (origin a k T G A,(0:ℝ)), 0 < rad x.1 →
      (field c (chartZ c x)).phaseDefect =
        (c*rad x.1)*|x.1.2| + (c*rad x.1)^3*|coef x.1| := by
  have ht : ContinuousAt (fun x : Data => x.1.1.1.1) (origin a k T G A,(0:ℝ)) := by fun_prop
  filter_upwards [ht.eventually (ok c k T)] with x hx hr
  rw [← actual_zoom,chartZ,raw_eq,defect hx hc hr]
  change c*|rad x.1*x.1.2|+c^3*rad x.1*|x.1.1.1.2*(rad x.1^2*x.1.1.2)| = _
  rw [mul_left_comm x.1.1.1.2,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos (pow_pos hr 2)]
  unfold coef
  ring

end CrossZero.UpperArc.Center
