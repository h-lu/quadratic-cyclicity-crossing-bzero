module

public import CrossZero.DulacBox

@[expose] public section

/-! Local transition at the moving saddle. Both section sizes can
be taken arbitrarily small, then remain fixed while parameters vary. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Saddle

def LeftSegment (p : Params) (a b : Plane) : Prop :=
  ∃ T > 0, ∃ γ, Segment p.field γ T ∧ γ 0 = a ∧ γ T = b ∧
    ∀ s ∈ Icc 0 T, (γ s).1 < 0

variable {d : ℝ}

namespace Form
variable (c : Form d)
def enter (W : ℝ) (z : Params × ℝ) : Plane :=
  c.back (z.1,z.2,W * exp (-c.H z))
def leave (U : ℝ) (z : Params × ℝ) : Plane :=
  c.back (z.1,U,z.2)

lemma enter_zero (W : ℝ) (p : Params) :
    c.enter W (p,0) = c.back (p,0,W) := by simp [enter,c.H0]

end Form

namespace Transit
variable (c : Transit d)

def data (W U : ℝ) (z : Params × ℝ) : Input := (z.1,z.2,W,z.2/U)
def coeff (W U : ℝ) (z : Params × ℝ) :=
  W * exp (c.S (data W U z) 1) * (1/U)^(c.expo z.1) * exp (-c.H (z.1,U))

lemma coeff_pos {W U : ℝ} (hw : 0 < W) (hu : 0 < U) (z : Params × ℝ) :
    0 < c.coeff W U z := by unfold coeff; positivity

lemma endpoints {W U : ℝ} {z : Params × ℝ} (ht : 0 < z.2) (hu : 0 < U)
    {y : ℝ → ℝ} (h0 : y 0 = 0) (hy : ∀ s : I, y s = c.S (data W U z) s) :
    c.back (c.path (data W U z) y 0) = c.enter W z ∧
    c.back (c.path (data W U z) y 1) = c.leave U (z.1,z.2^(c.expo z.1)*c.coeff W U z) := by
  have h1 : y 1 = c.S (data W U z) 1 := hy 1
  have e : (data W U z).u 1 = U := by
    rw [Input.u_one]
    change z.2 / (z.2/U) = U
    field_simp
  constructor
  · simp [Form.path, Form.w, Form.amp,Input.u_zero,Input.r_zero,h0,Input.W,Input.t,
      data,Form.enter]
  rw [Form.path, Form.w, Form.amp,e,Input.r_one,h1,Form.leave,coeff]
  apply congrArg c.back
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change W * exp (c.S (data W U z) 1) * (z.2/U)^(c.expo z.1) * exp (-c.H (z.1,U)) = _
  rw [show z.2 / U = z.2 * (1/U) by ring, Real.mul_rpow ht.le (by positivity)]
  ring

def Passage (W U : ℝ) := ContDiffAt ℝ 4 (c.coeff W U) (ref d,0) ∧
  0 < c.coeff W U (ref d,0) ∧
  ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), 0 < z.2 →
    LeftSegment z.1 (c.enter W z) (c.leave U (z.1,z.2^(c.expo z.1)*c.coeff W U z))

theorem passage : ∀ᶠ v in 𝓝 ((0:ℝ),(0:ℝ)), 0 < v.1 → 0 < v.2 → c.Passage v.1 v.2 := by
  let b := fun v : ℝ × ℝ => ((ref d,(0:ℝ),v.1,(0:ℝ)):Input)
  have hb : Tendsto b (𝓝 (0,0)) (𝓝 (start d)) :=
    (show ContinuousAt b (0,0) by unfold b; fun_prop)
  have hu : Tendsto (fun v : ℝ × ℝ => (ref d,v.2)) (𝓝 (0,0)) (𝓝 (ref d,0)) :=
    continuousAt_const.prodMk continuousAt_snd
  have ht : Tendsto (fun v => (b v,v.2)) (𝓝 (0,0)) (𝓝 (start d,0)) :=
    hb.prodMk_nhds continuousAt_snd
  filter_upwards [hb.eventually (c.Sc.eventually (by norm_num)),
    hb.eventually (eventually_eventually_nhds.mpr c.ode),
    ht.eventually (eventually_eventually_nhds.mpr c.path_good),
    hu.eventually (c.Hc.eventually (by norm_num))] with v hs ho he hh hw hU
  let g := data v.1 v.2
  have hg : ContDiffAt ℝ 4 g (ref d,0) := by unfold g data; fun_prop (disch := exact hU.ne')
  have eg : g (ref d,0) = b v := by simp [g,data,b]
  have hgt : Tendsto g (𝓝 (ref d,0)) (𝓝 (b v)) := by rw [← eg]; exact hg.continuousAt
  have hgt' : Tendsto (fun z => (g z,v.2)) (𝓝 (ref d,0)) (𝓝 (b v,v.2)) :=
    hgt.prodMk_nhds tendsto_const_nhds
  refine ⟨?_, c.coeff_pos hw hU _, ?_⟩
  · have h1 : ContDiffAt ℝ 4 (fun z => c.S (g z) 1) (ref d,0) := by
      rw [← eg] at hs
      exact (evalCLM (1:I) (E := ℝ)).contDiff.contDiffAt.comp _ (hs.comp _ (f := g) hg)
    have h2 : ContDiffAt ℝ 4 (fun z : Params × ℝ => (1/v.2)^(c.expo z.1)) (ref d,0) :=
      contDiffAt_const.rpow (ContDiffAt.comp (g := c.expo) (f := @Prod.fst Params ℝ)
        (ref d,0) (c.expoC.of_le (by norm_num : (4:ℕ∞ω) ≤ 11)) contDiffAt_fst) (by positivity)
    have h3 : ContDiffAt ℝ 4 (fun z : Params × ℝ => c.H (z.1,v.2)) (ref d,0) :=
      (hh.of_le (by norm_num : (4:ℕ∞ω) ≤ 10)).comp _
        (f := fun z : Params × ℝ => (z.1,v.2)) (contDiffAt_fst.prodMk contDiffAt_const)
    exact ((contDiffAt_const.mul h1.exp).mul h2).mul h3.neg.exp
  · filter_upwards [hgt.eventually ho,hgt'.eventually he,
      (show ContinuousAt (fun z : Params × ℝ => z.2) (ref d,0)
        by fun_prop).eventually (gt_mem_nhds hU)] with z hz hz' hs' htp
    obtain ⟨y,h₀,hy,hy'⟩ := hz
    have hj : (g z).j ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos htp hU,(div_lt_one hU).mpr hs'⟩
    have hseg := c.path_segment hj hy' (hz' hj htp (div_mul_cancel₀ _ hU.ne').symm y hy)
    obtain ⟨e₀,e₁⟩ := c.endpoints (W := v.1) htp hU h₀ hy
    rw [e₀,e₁] at hseg
    exact hseg

end Transit
end CrossZero.Saddle
