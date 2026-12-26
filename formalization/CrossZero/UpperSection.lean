module

public import CrossZero.UpperLinear

@[expose] public section

/-! The actual interface with the horizontal chart, in scaled
coordinates X=h x and Y=h²q, h=c m. The projected normal coordinate
defines the section, including when the scale m tends to zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n : ℕ} {K : Set BasePoint} {c a k u w : ℝ} {p : Settings} {z : Plane}

def ratio (z : Plane) := -1/z.1
def verticalScale (z : Plane) := z.2*ratio z*(1+ratio z)
def encode (c : ℝ) (p : Settings) (z : Plane) : State :=
  (c,atFoot (p,ratio z),verticalScale z)
def original (h : ℝ) (z : Plane) : Plane := (z.1/h,z.2/h^2-1)

lemma ratio_pos (hz : z.1 < 0) : 0 < ratio z :=
  div_pos_of_neg_of_neg (by norm_num) hz

lemma encode_c {r : ℕ∞ω} (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    ContDiffAt ℝ r (fun x : Settings × Plane => encode c x.1 x.2) (p,z) := by
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  have hr : ContDiffAt ℝ r (fun x : Settings × Plane => ratio x.2) (p,z) :=
    contDiffAt_const.div contDiffAt_snd.fst hz.ne
  have hf : ContDiffAt ℝ r atFoot (p,ratio z) := foot_c hh.ne'
  exact (contDiffAt_const (c := c)).prodMk ((hf.comp (p,z) (f := fun x : Settings × Plane => (x.1,ratio x.2))
    (contDiffAt_fst.prodMk hr)).prodMk ((contDiffAt_snd.snd.mul hr).mul (contDiffAt_const.add hr)))

lemma decode (hc : 0 < c) (hm : 0 < p.m) (hz : z.1 < 0) :
    plane (encode c p z) = original (c*p.m) z := by
  have hr := ratio_pos hz
  have hh : 0 < 1+ratio z := by positivity
  refine Prod.ext ?_ ?_
  · change -1/(c*(p.m*ratio z)) = z.1/(c*p.m)
    have h := hz.ne
    rw [ratio]
    field_simp
  · change verticalScale z/(c^2*(p.m*ratio z)*(p.m+p.m*ratio z))-1 = z.2/(c*p.m)^2-1
    rw [verticalScale,← mul_one_add]
    field_simp

lemma move_ratio (p : Settings) {R : ℝ} (hr : 0 < R) (t : ℝ) :
    move (atFoot (p,R),t) = atFoot (p,R*Real.exp t) := by
  have h : 0 < 1+R := by positivity
  have he : 0 < 1+R*Real.exp t := by positivity
  have ha : logistic (1/(1+R)) t = (1+R*Real.exp t)/(1+R) := by
    unfold logistic
    field_simp
    ring
  refine Prod.ext rfl (Prod.ext (mul_assoc _ _ _) ?_)
  change 1/(1+R)/logistic (1/(1+R)) t = 1/(1+R*Real.exp t)
  rw [ha]
  field_simp

namespace Section
variable (b : Chart K n)

def label (c : ℝ) (p : Settings) (z : Plane) :=
  ratio z * Real.exp (b.theta (encode c p z))

def normal (c : ℝ) (p : Settings) (z : Plane) := (b.rect (encode c p z)).2.2

lemma label_pos (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    0 < label b c p z := mul_pos (ratio_pos hz) (Real.exp_pos _)

set_option maxHeartbeats 500000 in
lemma label_c (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    ContDiffAt ℝ (n+1:ℕ) (fun x : Settings × Plane => label b c x.1 x.2) (p,z) :=
  (show ContDiffAt ℝ (n+1:ℕ) (fun x : Settings × Plane => ratio x.2) (p,z) from
    contDiffAt_const.div contDiffAt_snd.fst hz.ne).mul
    ((b.theta_c.contDiffAt.comp (p,z) (f := fun x : Settings × Plane => encode c x.1 x.2) (encode_c c p hz)).exp)

set_option maxHeartbeats 500000 in
lemma normal_c (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    ContDiffAt ℝ (n+1:ℕ) (fun x : Settings × Plane => normal b c x.1 x.2) (p,z) := by
  have he := encode_c (r := ↑(n+1:ℕ)) c p hz
  have hg := (graph_c b.coeff_c).contDiffAt.comp (p,z) (f := fun x : Settings × Plane => (c,atFoot (x.1,ratio x.2)))
    (he.fst.prodMk he.snd.fst)
  exact (he.snd.snd.sub hg).mul
    ((b.tau_c.contDiffAt.comp (p,z) (f := fun x : Settings × Plane => encode c x.1 x.2) he).exp)

lemma rect (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    b.rect (encode c p z) =
      (c,atFoot (p,label b c p z),normal b c p z) :=
  Prod.ext rfl (Prod.ext (move_ratio p (ratio_pos hz) _) rfl)

lemma read (hc : 0 < c) (hm : 0 < p.m) (hz : z.1 < 0) (hv : b.Valid (encode c p z)) :
    b.read c p (p.m*label b c p z) (normal b c p z) = original (c*p.m) z := by
  rw [Chart.read,← foot_eq hm,← rect b c p hz,hv.left,decode hc hm hz]

end Section
end CrossZero.UpperArc
