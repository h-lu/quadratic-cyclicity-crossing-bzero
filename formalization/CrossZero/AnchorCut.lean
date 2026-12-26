module

public import CrossZero.AnchorStops

@[expose] public section

/-! Move inward by the cube of the physical coefficient h. This
cut stays high, but h² log t tends to zero there, independently of
how close the original turn was to the saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}

lemma moderate_of_cube (c : ℝ) (ht : Tendsto Z F (𝓝 (0,p,0)))
    (he : ∀ᶠ i in F, 0 < c*(Z i).1 ∧ (c*(Z i).1)^3 ≤ (Z i).2.2) :
    moderate c F Z := by
  have hh : Tendsto (fun i => c*(Z i).1) F (𝓝 0) := by simpa using ht.fst_nhds.const_mul c
  have hq := ((Real.continuous_mul_log.continuousAt.tendsto.comp hh).mul hh).const_mul 3
  rw [zero_mul,zero_mul,mul_zero] at hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds ?_ ?_
  · filter_upwards [he] with i hi
    have hl := Real.log_le_log (pow_pos hi.1 _) hi.2
    rw [Real.log_pow] at hl
    norm_num at hl
    change 3*(c*(Z i).1*Real.log (c*(Z i).1)*(c*(Z i).1)) ≤ (c*(Z i).1)^2*_
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (c*(Z i).1))]
  filter_upwards [he,ht.snd_nhds.snd_nhds.eventually (gt_mem_nhds zero_lt_one)] with i hi hu
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (Real.log_nonpos ((pow_pos hi.1 _).le.trans hi.2) hu.le)

def earlier (c : ℝ) (z : Zoom) := atTime z (z.2.2+(c*z.1)^3)

lemma Approach.cut (e : Approach F Z (face β)) (hc : 0 < c) :
    Approach F (earlier c ∘ Z) (face β) ∧ moderate c F (earlier c ∘ Z) := by
  have ht := e.lim.snd_nhds.snd_nhds.add ((e.lim.fst_nhds.const_mul c).pow 3)
  simp only [mul_zero,zero_pow (by decide : (3:ℕ) ≠ 0),add_zero] at ht
  have hh : Approach F (earlier c ∘ Z) (face β) :=
    ⟨rfl,rfl,rfl,e.lim.fst_nhds.prodMk_nhds (e.lim.snd_nhds.fst_nhds.prodMk_nhds ht),
      e.point.mono fun _ hi => ⟨hi.1,hi.2.1,add_pos hi.2.2 (pow_pos (mul_pos hc hi.1) _)⟩⟩
  exact ⟨hh,moderate_of_cube c hh.lim (e.point.mono fun _ hi =>
    ⟨mul_pos hc hi.1,le_add_of_nonneg_left hi.2.2.le⟩)⟩

lemma earlier_test (hb : PeakBand f g M ε z) (ho : Both f g (zoom z))
    (he : Before M (UpperArc.field c z) (f.top (zoom z)))
    (ht : t ∈ Ioo 0 ε) (hl : z.2.2 < t) :
    Both f g (zoom (atTime z t)) ∧ 0 ≤ scaledD f (atTime z t) := by
  have hu : 0 < z.2.2 := ho.left.good.time
  have hp : (UpperArc.field c z).passes (atQ f z z.2.2) := by rw [← actual_zoom];exact ho.passes'
  have hr (u : ℝ) (hs : u ∈ Icc z.2.2 t) : Region f g z u := by
    have hj := (hb u ⟨hu.trans_le hs.1,hs.2.trans_lt ht.2⟩).1.region
    exact ⟨hj.left,hj.right,hj.actual,hj.openAt,hj.tail,hj.smooth⟩
  have hd := peak_time_strict f (z := z) ho.left.good.valid.ready.ratio hu hl
  have hh : OpenSpan (UpperArc.field c z) (atQ f z t) (atQ f z z.2.2) :=
    ⟨hd.le,Region.span hl.le hr hp⟩
  have hv := he _ (hb t ht).2 hd hh
  refine ⟨(hb t ht).1.region.actual.mp hh.left.passes,?_⟩
  rw [scaledD,Params.D_factor]
  exact mul_nonneg (sq_nonneg _) hv.le

end CrossZero.Cusp.Anchor
