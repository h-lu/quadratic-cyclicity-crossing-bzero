module

public import CrossZero.CornerFrame

@[expose] public section

/-! Signed moving endpoint and the exact factor in the horizontal
velocity after dividing time by the vertical decay rate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

structure End (c : ℝ) where
  τ : Settings → ℝ
  smooth : ContDiffAt ℝ 19 τ origin
  ref : τ origin = 0
  eq : ∀ᶠ p in 𝓝 origin, H c (p,τ p) = 0

theorem endpoint (c : ℝ) : Nonempty (End c) := by
  have hd : HasDerivAt (fun t => H c (origin,t)) 1 0 := by simpa using hasDerivAt_id' (0:ℝ)
  obtain ⟨e,he,hc,hz,_⟩ := implicit_finite (n := 19) (by decide)
    (H_c c).contDiffAt (by simp) hd one_ne_zero
  exact ⟨⟨e,hc,he,hz⟩⟩

namespace End
variable (e : End c)

def W (x : Family) :=
  let t := x.2
  let w := e.τ x.1
  1+Peak.n c x.1*(t+w)+Peak.b c x.1*Peak.d c x.1*(t^2+t*w+w^2)-
    Peak.B c x.1*Peak.d c x.1^2*(t+w)*(t^2+w^2)
def j (g : Graph c) (x : Family) := e.W x*g.m x/g.decay x
def M (g : Graph c) (x : Family) := x.2*(x.2-e.τ x.1)*e.j g x
def edge (p : Settings) := max 0 (e.τ p)

lemma near : Tendsto e.τ (𝓝 origin) (𝓝 0) := by simpa [e.ref] using e.smooth.continuousAt.tendsto

lemma W_c : ContDiffAt ℝ 19 e.W tip := by
  have h := e.smooth.comp tip (f := Prod.fst) contDiffAt_fst
  unfold W
  simp only [Peak.n,Peak.d,Peak.b,Peak.B,Settings.a,Settings.m,Settings.g,Settings.δ,Settings.b]
  fun_prop

@[simp] lemma W_ref (t : ℝ) : e.W (origin,t) = 1 := by
  simp [W,Peak.n,Peak.d,Peak.b,origin,atLimit,Settings.m]
@[simp] lemma j_ref (g : Graph c) : e.j g tip = 1 := by
  rw [j,g.at_tip,g.decay_tip];simp [tip]
@[simp] lemma M_ref (g : Graph c) : e.M g tip = 0 := by simp [M,tip]
@[simp] lemma edge0 : e.edge origin = 0 := by simp [edge,e.ref]

lemma edge_near : Tendsto e.edge (𝓝 origin) (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝 origin)).max e.near
  rw [max_self] at h
  exact h
lemma j_c (g : Graph c) : ContDiffAt ℝ 18 (e.j g) tip := by
  exact ((e.W_c.mul g.smooth.contDiffAt).of_le (by norm_num)).div g.decay_c.contDiffAt
    (by rw [g.decay_tip];norm_num)
lemma M_c (g : Graph c) : ContDiffAt ℝ 18 (e.M g) tip :=
  (contDiffAt_snd.mul (contDiffAt_snd.sub
    ((e.smooth.of_le (by norm_num)).comp tip (f := Prod.fst) contDiffAt_fst))).mul (e.j_c g)

lemma sub (p : Settings) (t : ℝ) :
    H c (p,t) - H c (p,e.τ p) = (t-e.τ p)*e.W (p,t) := by
  simp only [H,Equator.force,W];ring

lemma factor : ∀ᶠ p in 𝓝 origin, ∀ t : ℝ, H c (p,t) = (t-e.τ p)*e.W (p,t) := by
  filter_upwards [e.eq] with p hp t
  simpa only [hp,_root_.sub_zero] using e.sub p t

lemma signed : ∀ᶠ p in 𝓝 origin, -p.k = e.τ p * e.W (p,0) := by
  filter_upwards [e.factor] with p hp
  simpa [H,Equator.force,neg_mul] using congrArg Neg.neg (hp 0)

lemma speed (g : Graph c) :
    ∀ᶠ p in 𝓝 origin, ∀ t : ℝ, e.M g (p,t) = t*g.curve (p,t)/g.decay (p,t) := by
  filter_upwards [e.factor] with p hp t
  simp only [Graph.curve,hp,M,j];ring

lemma positive (g : Graph c) :
    ∀ᶠ x in 𝓝 tip, 0 < e.W x ∧ 0 < g.decay x ∧ 0 < e.j g x ∧
      (e.edge x.1 < x.2 ↔ 0 < x.2 ∧ 0 < H c x) := by
  filter_upwards [e.W_c.continuousAt.eventually (lt_mem_nhds
      (show 0 < e.W tip by simp [tip])),
    g.decay_c.continuous.continuousAt.eventually (lt_mem_nhds
      (show 0 < g.decay tip by simp)),continuousAt_fst.eventually e.factor] with x hw hd hh
  refine ⟨hw,hd,div_pos (mul_pos hw (g.pos _)) hd,?_⟩
  rw [edge,max_lt_iff,show H c x = _ from hh x.2,mul_pos_iff_of_pos_right hw,sub_pos]

end End
end CrossZero.UpperArc.Corner
