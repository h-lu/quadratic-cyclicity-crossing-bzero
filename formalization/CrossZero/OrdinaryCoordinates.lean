module

public import CrossZero.OrientationField
public import CrossZero.PhysicalScale

@[expose] public section

/-! Inverse chart and physical parameters for a finite bounded
slow scale. All limiting quantities may vary simultaneously. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {c a k T b g : ℝ} {z : Zoom}

def bounded (a k b g : ℝ) : Settings := ((1,a),(k,b),(g,0))

def fullZoom (c h : ℝ) (p : Params) (u : ℝ) : Zoom :=
  (h/c,((1,p.α/h),(p.k/h^2,p.b/h),(p.B/h^2,p.δ)),h^2*u)

lemma fullZoom_field {h : ℝ} (hc : 0 < c) (hh : 0 < h) (p : Params) (u : ℝ) :
    field c (fullZoom c h p u) = p := by
  simp [field,fullZoom,Settings.actual,Settings.m,Settings.a,Settings.k,Settings.g,Settings.b,
    Settings.δ,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hh.ne',
    mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne'),Params.α,Params.k,Params.δ,Params.b,Params.B]

lemma fullZoom_height {h : ℝ} (hc : 0 < c) (hh : 0 < h) (p : Params) (u : ℝ) :
    heightQ c (fullZoom c h p u) = u := by
  simp [heightQ,Q,fullZoom,zoom,Settings.m,mul_div_cancel₀ _ hc.ne',
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

namespace Center
def spatial (z : Zoom) : Triple := ((z.1,z.2.1.k),z.2.2)

def decodeZ (c : ℝ) (z : Zoom) : Data :=
  ((((spatial z,z.2.1.a),z.2.1.g-z.2.1.k/Mixed.gain (coeff c (spatial z))),
    z.2.1.b+z.2.1.a*shape c (spatial z)),z.2.1.δ)

lemma chartZ_decode (c : ℝ) (hm : z.2.1.m = 1) : chartZ c (decodeZ c z) = z := by
  simp only [chartZ,decodeZ,normalized,normal,spatial,sub_add_cancel,add_sub_cancel_right]
  rw [← hm]

lemma bounded_profile (a k b g : ℝ) : profile a k (g-k) (b+a) = bounded a k b g := by
  simp [profile,bounded]

lemma decode_limit (c a k T b g : ℝ) :
    Tendsto (decodeZ c) (𝓝 ((0:ℝ),bounded a k b g,T)) (𝓝 (origin a k T (g-k) (b+a),0)) := by
  let z := ((0:ℝ),bounded a k b g,T)
  have he : spatial z = basePt k T := rfl
  have hc : ContinuousAt spatial z := by unfold spatial Settings.k;fun_prop
  have hs := (shape_c c k T 0).continuousAt.comp_of_eq (f := spatial) hc he
  have hg := (coeff_c (r := 1) c).continuous.continuousAt.comp (f := spatial) hc
  have hg' : coeff c (spatial z) = 0 := he ▸ coeff0 _ _ _
  have hh := Mixed.gain_smooth.continuousAt.comp_of_eq
    (f := fun y => coeff c (spatial y)) hg hg'
  have hn : Mixed.gain (coeff c (spatial z)) ≠ 0 := by rw [hg',Mixed.gain_zero];norm_num
  have hd : ContinuousAt (decodeZ c) z := by
    unfold decodeZ Settings.a Settings.b Settings.g Settings.k Settings.δ
    fun_prop (disch := exact hn)
  have hv : decodeZ c z = (origin a k T (g-k) (b+a),0) := by
    simp only [decodeZ,he,coeff0,shape0,Mixed.gain_zero,mul_one,div_one];rfl
  rw [← hv]
  exact hd

end Center

namespace Finite
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u : ι → ℝ}
    (s : Finite F p h u a k T)
include s

lemma full_chart (c : ℝ) (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g)) :
    Tendsto (fun i => fullZoom c (h i) (p i) (u i)) F (𝓝 ((0:ℝ),bounded a k b g,T)) := by
  have hd : Tendsto (fun i => (p i).δ) F (𝓝 0) := continuousAt_snd.snd.snd.snd.tendsto.comp s.field
  have hm : Tendsto (fun i => h i/c) F (𝓝 0) := by simpa using s.small.div_const c
  exact hm.prodMk_nhds (((tendsto_const_nhds.prodMk_nhds s.tilt).prodMk_nhds
    ((s.force.prodMk_nhds hb).prodMk_nhds (hg.prodMk_nhds hd))).prodMk_nhds s.height)

end Finite
end CrossZero.UpperArc
