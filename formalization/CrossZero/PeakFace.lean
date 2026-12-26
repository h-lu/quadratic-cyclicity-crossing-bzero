module

public import CrossZero.PeakIdeal

@[expose] public section

/-! Exact affine restrictions of the two signed endpoint coefficients
on the scale-zero face near the saddle. -/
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

namespace Shot
variable (f : Shot w c v a J)

def endL := f.endpoint ∘ chartZ c
def lineL (x : Axes) := f.f.star (atLimit x.1.1.2 x.1.1.1.1.2)

lemma endL_c (G A : ℝ) : ContDiffAt ℝ 8 f.endL (origin a (-1) 0 G A,0) := by
  have h := endpoint_c (p := profile a (-1) G A) rfl rfl f
  rw [← chartZ_origin c] at h
  exact h.comp _ (chartZ_c _ _ _ _ _ _ 8)

lemma lineL_c (G A : ℝ) : ContinuousAt f.lineL (origin a (-1) 0 G A) := by
  have ht : ContinuousAt (fun x : Axes => atLimit x.1.1.2 x.1.1.1.1.2)
      (origin a (-1) 0 G A) := by unfold atLimit;fun_prop
  exact f.f.star_c.continuousAt.comp_of_eq ht rfl

@[simp] lemma lineL0 (G A : ℝ) : f.lineL (origin a (-1) 0 G A) = pos (-a) := f.f.star0

lemma face_eval (u k T G A : ℝ) :
    f.endL (origin u k T G A,0) =
      f.endL (origin u k T 0 0,0)+G-f.f.star (atLimit u k)*A := by
  simp only [endL,Function.comp_apply,chartZ_origin,endpoint,starY,
    zoom_zero (p := profile u k G A) rfl,zoom_zero (p := profile u k 0 0) rfl,
    w.reduced_zero (Nat.succ_pos _),leading]
  simp only [Center.profile,Settings.m,Settings.a,Settings.b,Settings.g,Settings.k]
  ring

lemma face_axis : ∀ᶠ x : Slice in 𝓝 (basePt (-1) 0,a),
    f.endL (origin x.2 x.1.1.2 x.1.2 0 0,0) = 0 := by
  let j (x : Slice) : Data := (((x,0),0),0)
  have hj : ContDiffAt ℝ 8 j (basePt (-1) 0,a) := by unfold j;fun_prop
  let F := f.endL ∘ j
  have hc : ContDiffAt ℝ 8 F (basePt (-1) 0,a) := (f.endL_c 0 0).comp _ (f := j) hj
  let u (x : Slice) (r : ℝ) : Slice := (((r,x.1.1.2),x.1.2),x.2)
  have hu : ContinuousAt (fun x => u x 0) (basePt (-1) 0,a) := by unfold u;fun_prop
  filter_upwards [hu.eventually (hc.eventually (by simp)),
    hu.eventually (eventually_eventually_nhds.mpr (endpoint_zero f))] with x hx he
  have ht : Tendsto (u x) (𝓝[>] 0) (𝓝 (u x 0)) :=
    (show ContinuousAt (u x) 0 by unfold u;fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have h := hx.continuousAt.tendsto.comp ht
  have hh : F ∘ u x =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [ht.eventually he,self_mem_nhdsWithin] with r hr hs
    exact hr hs
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' hh.symm)

lemma endL_face (G A : ℝ) : ∀ᶠ x in 𝓝 (origin a (-1) 0 G A),
    f.endL (face x,0) = x.1.2 - f.lineL x*x.2 := by
  filter_upwards [continuousAt_fst.fst.eventually f.face_axis] with x hx
  rw [face,face_eval,hx,zero_add,lineL]


end Shot

def mirror (x : Axes) : Axes := ((reverse x.1.1,x.1.2),-x.2)

@[fun_prop] lemma mirror_c {n : ℕ∞ω} : ContDiff ℝ n mirror := by
  unfold mirror reverse;fun_prop

lemma flip_chartZ (c : ℝ) (x : Data) :
    revZ (chartZ c x) = chartZ c (mirror x.1,-x.2) := by
  simp [revZ,swap,chartZ,mirror,reverse,normalized,Center.normal,Settings.flip,
    Settings.m,Settings.a,Settings.b,Settings.k,Settings.g,Settings.δ,sub_eq_add_neg,add_comm]

namespace Shot
variable (g : Shot w c v (-a) J)

def endR := g.endpoint ∘ revZ ∘ chartZ c
def lineR := g.lineL ∘ mirror

lemma endR_c (G A : ℝ) : ContDiffAt ℝ 8 g.endR (origin a (-1) 0 G A,0) := by
  have h := endpoint_c (p := (Center.profile a (-1) G A).flip) (by simp;rfl)
    (by simp;rfl) g
  have h' := h.comp ((0:ℝ),Center.profile a (-1) G A,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  rw [← chartZ_origin c] at h'
  exact h'.comp _ (chartZ_c _ _ _ _ _ _ 8)

lemma lineR_c (G A : ℝ) : ContinuousAt g.lineR (origin a (-1) 0 G A) :=
  (g.lineL_c G (-A)).comp_of_eq (f := mirror) (mirror_c (n := 1)).continuous.continuousAt rfl

@[simp] lemma lineR0 (G A : ℝ) : g.lineR (origin a (-1) 0 G A) = pos a := by
  exact (g.lineL0 G (-A)).trans (by rw [neg_neg])

lemma endR_face (G A : ℝ) : ∀ᶠ x in 𝓝 (origin a (-1) 0 G A),
    g.endR (face x,0) = x.1.2 + g.lineR x*x.2 := by
  filter_upwards [(mirror_c (n := 1)).continuous.continuousAt.eventually
    (g.endL_face G (-A))] with x hx
  rw [endR,Function.comp_apply,Function.comp_apply,flip_chartZ,neg_zero]
  change g.endL (face (mirror x),0) = _
  rw [hx,lineR,Function.comp_apply]
  change x.1.2 - _ * -x.2 = _
  ring

end Shot
end CrossZero.UpperArc.Peak
