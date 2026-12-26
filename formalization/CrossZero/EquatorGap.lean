module

public import CrossZero.EquatorProfile
public import CrossZero.OrdinaryNumerator

@[expose] public section

/-! Divide the difference of the limiting units by the tilt,
including on the symmetric face, before taking s to zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}
open Saddle
variable {L R : Family → ℝ}

def delta (L R : Family → ℝ) (z : Plane) :=
  R (face (-z.2,z.1)) - L (face (z.2,z.1))

lemma delta_c (hl : ContDiffAt ℝ 2 L (tip a)) (hr : ContDiffAt ℝ 2 R (tip (-a))) :
    ContDiffAt ℝ 2 (delta L R) (0,a) :=
  (hr.comp ((0:ℝ),a) (f := fun z : Plane => face (-z.2,z.1))
    ((face_c).contDiffAt.comp _ (contDiffAt_snd.neg.prodMk contDiffAt_fst))).sub
  (hl.comp ((0:ℝ),a) (f := fun z : Plane => face (z.2,z.1))
    ((face_c).contDiffAt.comp _ (contDiffAt_snd.prodMk contDiffAt_fst)))

lemma FaceLaw.delta_eq (hl : FaceLaw a L) (hr : FaceLaw (-a) R) :
    ∀ᶠ z : Plane in 𝓝 (0,a), 0 < z.1 →
      z.1*delta L R z = gapData ((1,E 1 (1/z.1)),z.2) := by
  have ht : ContinuousAt (fun z : Plane => (-z.2,z.1)) (0,a) := by fun_prop
  have hs : ContinuousAt (fun z : Plane => (z.2,z.1)) (0,a) := by fun_prop
  filter_upwards [ht.eventually hr,hs.eventually hl] with z h₁ h₂ hz
  unfold delta
  rw [mul_sub,h₁ hz,h₂ hz]
  rfl

lemma regular (hs : 0 < s) : Regular 1 (1/s) := ⟨by positivity,by unfold base;positivity⟩

lemma FaceLaw.extend (hl : FaceLaw a L) (hr : FaceLaw (-a) R)
    (hL : ContDiffAt ℝ 2 L (tip a)) (hR : ContDiffAt ℝ 2 R (tip (-a))) :
    ∃ G : ℝ → ℝ, ContDiffAt ℝ 1 G 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), s*G s = gap a 1 (E 1 (1/s)) := by
  have hc := delta_c hL hR
  have ht : Tendsto (fun s : ℝ => (s,a)) (𝓝[>] 0) (𝓝 (0,a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  have he := ht.eventually (eventually_eventually_nhds.mpr (hl.delta_eq hr))
  by_cases ha : a = 0
  · subst a
    refine ⟨fun s => divide (delta L R) (s,0),
      (divide_smooth_zero (n := 0) hc).comp (0:ℝ) (f := fun s => (s,0))
        (contDiffAt_id.prodMk contDiffAt_const),?_⟩
    have hi := ht.eventually (hc.eventually (by norm_num))
    filter_upwards [hi,he,self_mem_nhdsWithin] with s sh hg hs
    have hd := (lastD_eq (n := 1) (sh.of_le (by norm_num))).const_mul s
    have hh := (show ContinuousAt (fun t : ℝ => (s,t)) 0 from
      continuousAt_const.prodMk continuousAt_id).eventually hg
    have h' : HasDerivAt (fun t => gapData ((1,E 1 (1/s)),t))
        (s*lastD (delta L R) (s,0)) 0 :=
      hd.congr_of_eventuallyEq (hh.mono fun _ h => (h hs).symm)
    simpa only [gap,divide,↓reduceIte,lastD] using h'.deriv.symm
  refine ⟨fun s => delta L R (s,a)/a,
    ((hc.comp (0:ℝ) (f := fun s => (s,a)) (contDiffAt_id.prodMk contDiffAt_const)).div_const
      a).of_le (by norm_num),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with s hg hs
  apply mul_left_cancel₀ ha
  rw [gap_eq,mul_left_comm,mul_div_cancel₀ _ ha]
  exact hg.self_of_nhds hs

end CrossZero.UpperArc.Equator
