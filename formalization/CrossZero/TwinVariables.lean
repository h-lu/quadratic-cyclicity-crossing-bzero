module

public import CrossZero.PhysicalContact

@[expose] public section

/-! Coordinates near simultaneous endpoint contact. We keep the
height as a separate argument for differentiation, and place
a,b,δ last for successive differences. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Twin
open Horizontal Saddle
variable {n N : ℕ} {v c a k T M β γ : ℝ}
  {b : Chart (outer M) (n+1)} {w : Weight b (N+1)}

abbrev Data := Far.Data
def ref (a k β γ T : ℝ) : Data := (((((0,γ),(k,T)),a),β),0)
abbrev radius (x : Data) := x.1.1.1.1.1
abbrev G (x : Data) := x.1.1.1.1.2
abbrev K (x : Data) := x.1.1.1.2.1
abbrev height (x : Data) := x.1.1.1.2.2
abbrev tilt (x : Data) := x.1.1.2
abbrev coeff (x : Data) := x.1.2
abbrev drift (x : Data) := x.2
def mag (x : Data) := |coeff x| + |tilt x|

def setting (x : Data) : Settings := ((1,tilt x),(K x,coeff x),(G x,drift x))
def zoomAt (x : Data) (t : ℝ) : Zoom := (radius x,setting x,t)
def Z (x : Data) := zoomAt x (height x)
def level (x : Data) (t : ℝ) : Data :=
  ((((x.1.1.1.1,(K x,t)),tilt x),coeff x),drift x)
def vary (x : Data × ℝ) := level x.1 x.2
def diff (F : Data → ℝ) (x : Data) := lastD (F ∘ vary) (x,height x)

@[simp] lemma level_self (x : Data) : level x (height x) = x := rfl
@[simp] lemma level_level (x : Data) (t u : ℝ) : level (level x t) u = level x u := rfl
@[simp] lemma Z_ref (a k β γ T : ℝ) : Z (ref a k β γ T) = (0,bounded a k β γ,T) := rfl
@[simp] lemma Z_level (x : Data) (t : ℝ) : Z (level x t) = zoomAt x t := rfl
@[simp] lemma mag_level (x : Data) (t : ℝ) : mag (level x t) = mag x := rfl
@[simp] lemma tilt_level (x : Data) (t : ℝ) : tilt (level x t) = tilt x := rfl
@[simp] lemma coeff_level (x : Data) (t : ℝ) : coeff (level x t) = coeff x := rfl
@[simp] lemma drift_level (x : Data) (t : ℝ) : drift (level x t) = drift x := rfl
@[simp] lemma radius_level (x : Data) (t : ℝ) : radius (level x t) = radius x := rfl
@[simp] lemma level_ref (a k β γ T t : ℝ) : level (ref a k β γ T) t = ref a k β γ t := rfl

@[fun_prop] lemma setting_c {s : ℕ∞ω} : ContDiff ℝ s setting := by
  unfold setting tilt K coeff G drift;fun_prop
@[fun_prop] lemma Z_c {s : ℕ∞ω} : ContDiff ℝ s Z := by unfold Z zoomAt radius height;fun_prop
@[fun_prop] lemma vary_c {s : ℕ∞ω} : ContDiff ℝ s vary := by
  unfold vary level K tilt coeff drift;fun_prop
@[fun_prop] lemma level_c {s : ℕ∞ω} (t : ℝ) : ContDiff ℝ s (fun x => level x t) :=
  vary_c.comp (contDiff_id.prodMk contDiff_const)

lemma diff_c {F : Data → ℝ} {x : Data} (hc : ContDiffAt ℝ (n+1:ℕ) F x) :
    ContDiffAt ℝ n (diff F) x := by
  have hh : ContDiffAt ℝ (n+1:ℕ) (F ∘ vary) (x,height x) :=
    hc.comp _ (f := vary) vary_c.contDiffAt
  exact (lastD_smooth hh).comp x (f := fun y => (y,height y)) (by unfold height;fun_prop)

lemma diff_eq {F : Data → ℝ} {x : Data} {t : ℝ}
    (hc : ContDiffAt ℝ (n+1:ℕ) F (level x t)) :
    HasDerivAt (fun u => F (level x u)) (diff F (level x t)) t :=
  lastD_eq (n := n) (x := (x,t)) (g := F ∘ vary) (hc.comp _ (f := vary) vary_c.contDiffAt)

lemma symmetric_side (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∃ j : Side w c v (-a) k T, a = 0 → f.L = j.L := by
  by_cases ha : a = 0
  · have he : a = -a := by rw [ha,neg_zero]
    have hh (d : ℝ) (hd : a = d) : ∃ j : Side w c v d k T, f.L = j.L := by
      subst d;exact ⟨f,rfl⟩
    obtain ⟨j,hj⟩ := hh (-a) he
    exact ⟨j,fun _ => hj⟩
  exact ⟨g,fun h => (ha h).elim⟩

lemma zero_rev (f : Side w c v a k T) (g : Side w c v (-a) k T) (hf : f.L = g.L)
    (x : Data) : numerator f g (Z (Far.x₀ x)) = 0 := by
  have h : revZ (Z (Far.x₀ x)) = Z (Far.x₀ x) := by
    simp [Far.x₀,Z,zoomAt,revZ,swap,setting,Settings.flip,Settings.m,Settings.k,Settings.a,
      Settings.b,Settings.g,Settings.δ,tilt,coeff,drift]
  have ht : f.logRate = g.logRate := by
    ext y
    simp only [Side.logRate,Side.rate,hf]
  rw [numerator,h]
  simp only [Side.reduced,Side.Y,Side.changeRate,ht,Side.rate,hf]
  ring

end CrossZero.UpperArc.Twin
