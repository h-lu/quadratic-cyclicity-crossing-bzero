module

public import CrossZero.DoubleWeight

@[expose] public section

/-! Integrating the scalar equation on a true positive interval.
In the original angular variable the source is supported strictly
before the selected incoming angle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}
open MeasureTheory

lemma positive_transport {G B R : ℝ → ℝ} (hl : 0 < l) (hw : l ≤ w)
    (hc : ∀ x > 0, ContinuousAt G x) (hb : 0 < B l)
    (he : ∀ x ∈ Icc l w, 0 < G x ∧ 0 ≤ R x ∧
      ∃ b, HasDerivAt B b x ∧ G x*b = R x-B x) : 0 < B w := by
  let S := {x : ℝ | 0 < x ∧ 0 < G x}
  let H (x : ℝ) := (G x)⁻¹
  let Z (x : ℝ) := Real.exp (∫ t in l..x, H t)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (Ioi_mem_nhds hx.1) ((hc _ hx.1).eventually (lt_mem_nhds hx.2))
  have hH : ContinuousOn H S :=
    fun x hx => ((hc _ hx.1).inv₀ hx.2.ne').continuousWithinAt
  have hZ (x) (hx : x ∈ Icc l w) : HasDerivAt Z (Z x * H x) x := by
    have hi : uIcc l x ⊆ S := by
      rw [uIcc_of_le hx.1]
      exact fun t ht => ⟨hl.trans_le ht.1,(he _ (Icc_subset_Icc_right hx.2 ht)).1⟩
    have ht := hi right_mem_uIcc
    exact (intervalIntegral.integral_hasDerivAt_right (hH.mono hi).intervalIntegrable
      (hH.stronglyMeasurableAtFilter ho _ ht) (hH.continuousAt (ho.mem_nhds ht))).exp
  have hp (x) : 0 < Z x := Real.exp_pos _
  have hd (x) (hx : x ∈ Icc l w) :
      HasDerivAt (fun t => Z t*B t) (Z x*R x/G x) x := by
    obtain ⟨hg,_,b,hd,he'⟩ := he _ hx
    refine ((hZ _ hx).mul hd).congr_deriv ?_
    unfold H
    field_simp
    linear_combination Z x * he'
  have hm : MonotoneOn (fun t => Z t*B t) (Icc l w) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hk := interior_subset ht
    rw [(hd _ hk).deriv]
    exact div_nonneg (mul_nonneg (hp _).le (he _ hk).2.1) (he _ hk).1.le
  exact pos_of_mul_pos_right ((mul_pos (hp _) hb).trans_le
    (hm (left_mem_Icc.mpr hw) (right_mem_Icc.mpr hw) hw)) (hp _).le

lemma D_cont (c : ℝ) (p : Settings) (x : ℝ) (hx : 0 < x) : ContinuousAt (D c p) x :=
  continuousAt_const.mul ((continuousAt_id.add continuousAt_const).add
    (continuousAt_const.div continuousAt_id hx.ne'))

def low (κ : ℝ) := 1-3*κ
def start (κ : ℝ) := 1-2*κ
def high (κ : ℝ) := 1+2*κ

namespace Kernel
variable (g : Kernel c)
def pull (κ : ℝ) (x : Family) := g.B (par κ x.1,coord κ x.2)

lemma pull_c (κ : ℝ) : ContDiff ℝ 16 (g.pull κ) :=
  g.smooth.comp (f := fun x : Family => (par κ x.1,coord κ x.2)) (by unfold par coord;fun_prop)

lemma pull_pos (hκ : 0 < κ) (p : Settings) : 0 < g.pull κ (p,low κ) := by
  have hh : coord κ (low κ) = -3 := by unfold coord low;field_simp;ring
  rw [pull,hh]
  have he := (abs_le.mp (g.close (par κ p) (-3))).1
  rw [source,Real.smoothTransition.one_of_one_le (by norm_num)] at he
  linarith

def Law (κ : ℝ) (p : Settings) := ∀ w ∈ Icc (low κ) (high κ), ∃ d,
  HasDerivAt (fun t => g.pull κ (p,t)) d w ∧
    D c p w*d = source (coord κ w) - g.pull κ (p,w)

lemma laws : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 baseP, g.Law κ p := by
  have ht : Tendsto (fun κ : ℝ => (κ,(0:Settings))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr g.law),self_mem_nhdsWithin]
    with κ h hκ
  change 0 < κ at hκ
  have hp : Tendsto (par κ) (𝓝 baseP) (𝓝 (κ,0)) := by
    simpa [par] using (show ContinuousAt (par κ) baseP by unfold par;fun_prop).tendsto
  filter_upwards [hp.eventually h] with p he w hw
  have hc : coord κ w ∈ zone :=
    ⟨(le_div_iff₀ hκ).mpr (by unfold low at hw;linarith [hw.1]),
     (div_le_iff₀ hκ).mpr (by unfold high at hw;linarith [hw.2])⟩
  obtain ⟨d,hd,he'⟩ := he _ hc
  have hi : HasDerivAt (coord κ) (1/κ) w := ((hasDerivAt_id' w).sub_const 1).div_const κ
  refine ⟨_,hd.comp w hi,?_⟩
  have hh := speed_eq c hκ p (coord κ w)
  rw [coord_eq hκ] at hh
  rw [← hh,← show speed c (par κ p,coord κ w)*d =
      source (coord κ w)-g.pull κ (p,w) from he']
  field_simp

end Kernel
end CrossZero.UpperArc.Double
