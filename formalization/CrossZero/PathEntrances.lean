module

public import CrossZero.PathDrift

@[expose] public section

/-! Smooth finite parts on both sides at zero drift. Their values on
the face r=t=0 are the explicit endpoint actions for all nearby g. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable (P : Setup)

def entranceL (x : Full) : Zoom := (x.1.1.1,source x,P.l.L (coord x))
def entranceR (x : Full) : Zoom := (x.1.1.1,(source x).flip,P.j.L (swap (coord x)))

lemma entryL (x : Full) : zoom (P.entranceL x) = P.l.entry (coord x) := rfl
lemma entryR (x : Full) : zoom (P.entranceR x) = P.j.entry (swap (coord x)) :=
  revZ_zoom (x.1.1.1,source x,P.j.L (swap (coord x)))

lemma entranceL_c : ContDiffAt ℝ 8 P.entranceL 0 := by
  have hh := P.l.L_c
  rw [← coord_zero] at hh
  exact contDiffAt_fst.fst.fst.prodMk (source_c.contDiffAt.prodMk
    (hh.comp _ (f := coord) coord_c.contDiffAt))

lemma entranceR_c : ContDiffAt ℝ 8 P.entranceR 0 := by
  have hh := P.j.L_c
  rw [← swap_zero] at hh
  exact contDiffAt_fst.fst.fst.prodMk ((Settings.flip_c.comp source_c).contDiffAt.prodMk
    (hh.comp _ (f := fun x => swap (coord x)) (by fun_prop)))

lemma faceL (g : ℝ) : P.entranceL (atPath 0 0 g 0) = (0,leftP g,uL) := by
  simp only [entranceL,coord_face,P.l.L₀];rfl

lemma faceR (g : ℝ) : P.entranceR (atPath 0 0 g 0) = (0,rightP g,uR) := by
  simp only [entranceR,coord_face,show swap (Peak.ref 1,0) = (Peak.ref (-1),0) from
    swap_limit _ _ _,P.j.L₀,neg_neg];rfl

lemma eL : P.entranceL 0 = (0,leftP 0,uL) := P.faceL 0
lemma eR : P.entranceR 0 = (0,rightP 0,uR) := P.faceR 0

lemma right_d : (rightP 0).δ = 0 := neg_zero

def AL (z : Arg) := P.w.finiteValue P.c (fixedV P.v) (P.entranceL (z,0))
def AR (z : Arg) := P.w.finiteValue P.c (fixedV P.v) (P.entranceR (z,0))

lemma AL_face (g : ℝ) : P.AL ((0,0),g) = leftAction g := by
  unfold AL
  rw [show (((0,0),g),0) = atPath 0 0 g 0 from rfl,P.faceL,Weight.finiteValue_zero]
  rfl

lemma AR_face (g : ℝ) : P.AR ((0,0),g) = rightAction g := by
  unfold AR
  rw [show (((0,0),g),0) = atPath 0 0 g 0 from rfl,P.faceR,Weight.finiteValue_zero]
  rfl

lemma AR_deriv : lastD P.AR 0 < 0 := by
  change deriv (fun g => P.AR ((0,0),g)) 0 < 0
  simp only [P.AR_face]
  exact rightAction_deriv

lemma AL_smooth : ContDiffAt ℝ 8 P.AL 0 := by
  have hc := (P.w.finite_smooth (by decide) (by decide) rfl rfl left_ord P.l.exit P.l.norm
    (V := fixedV P.v) P.l.level.1 contDiffAt_const).1
  rw [← P.eL] at hc
  exact (hc.of_le (by norm_num : (8:ℕ∞ω) ≤ ↑(8+1:ℕ))).comp _ (f := fun z => P.entranceL (z,0))
    (P.entranceL_c.comp _ (f := fun z => (z,0)) (by fun_prop))

lemma AR_smooth : ContDiffAt ℝ 8 P.AR 0 := by
  have hc := (P.w.finite_smooth (by decide) (by decide) rfl right_d right_ord P.j.exit P.j.norm
    (V := fixedV P.v) P.j.level.1 contDiffAt_const).1
  rw [← P.eR] at hc
  exact (hc.of_le (by norm_num : (8:ℕ∞ω) ≤ ↑(8+1:ℕ))).comp _ (f := fun z => P.entranceR (z,0))
    (P.entranceR_c.comp _ (f := fun z => (z,0)) (by fun_prop))

end Setup
end CrossZero.Transition
