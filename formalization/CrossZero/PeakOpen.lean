module

public import CrossZero.PeakDifference
public import CrossZero.UpperOpen

@[expose] public section

/-! Actual regular and transverse passage arbitrarily close
to the moving saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

lemma high (L : ℝ) : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
    L < f.top x ∧ (x.1.actual c).regular (f.top x) := by
  have he : Tendsto f.e.height (𝓝 (ref a,0)) (𝓝 1) := by
    simpa using f.e.height_c.continuousAt.tendsto
  have ht : Tendsto (fun x : Family => L*(c*x.1.m)^2) (𝓝 (ref a,0)) (𝓝 0) := by
    have hh : ContinuousAt (fun x : Family => L*(c*x.1.m)^2) (ref a,0) := by
      unfold Settings.m;fun_prop
    simpa [ref] using hh.tendsto
  have hy := turnY_t a f.power
  filter_upwards [ht.eventually_lt (he.comp hy) one_pos,
    hy.eventually (f.e.regular f.exit.scale)] with x hx hr hm hh
  exact ⟨(lt_div_iff₀ (pow_pos (mul_pos f.exit.scale hm) 2)).mpr hx,(hr hm).mpr (pow_pos hh _)⟩

def extension (x : Family) := b.floor c x.1 + f.tail x

lemma extension_c : ContDiffAt ℝ 8 f.extension (ref a,0) :=
  ((f.exit.floor_c.of_le (by norm_num)).comp (ref a,0) (f := Prod.fst) contDiffAt_fst).add
    (f.tail_c (by decide))

lemma extension_zero : f.extension (ref a,0) = 0 := by
  obtain ⟨R,_,he⟩ := f.small (by decide)
  rw [extension,f.exit.floor_zero,he]
  simp [ref]

lemma Live.clear {f : Shot w c v a J} (h : f.Live x) :
    CrossZero.Clear (x.1.actual c).field (upperTurn x.1.δ (f.top x)) := by
  have hf := h.good.valid.ready.clear h.good.range f.level h.openAt
  obtain ⟨R,hR,γ,hd,h0,he,hn⟩ := h.good.upper
  exact hf.prepend hR hd h0 he fun t ht hh => by linarith [hn t ht,hh.2]

lemma transverse : ∀ᶠ x in 𝓝 (ref a,0), f.Live x →
    (x.1.actual c).transShot 1 (f.top x) := by
  let z (x : Family) : Plane := (0,f.extension x-1)
  have h₁ := Params.field_continuous.continuousAt.comp
    (f := fun x : Family => x.1.actual c) (x := (ref a,0))
    ((actual_c (r := 1) c).continuous.continuousAt.comp continuousAt_fst)
  have hz : ContinuousAt z (ref a,0) :=
    continuousAt_const.prodMk (f.extension_c.continuousAt.sub continuousAt_const)
  have hv : ContinuousAt (fun x : Family => ((x.1.actual c).field.eval (z x)).1)
      (ref a,0) := (continuousAt_quadField_eval_comp h₁ hz).fst
  have hp : 0 < (((ref a).actual c).field.eval (z (ref a,0))).1 := by
    simp only [show (ref a).actual c = 0 from actual_limit _ _ _,Params.field,Y_eval,z,extension_zero,q]
    norm_num
  filter_upwards [f.high 0,
    hv.eventually (lt_mem_nhds hp)] with x hx hu h
  refine ⟨(hx h.good.valid.ready.ratio h.good.time).1.ne',one_ne_zero,?_,?_⟩
  · rw [one_smul];exact h.clear
  · have he : (x.1.actual c).shot 1 (f.top x) = (((x.1.actual c).shot 1 (f.top x)).1,z x) := by
      have hs := Params.shot_spec (p := x.1.actual c) (Q := f.top x) (σ := 1)
        (by rw [one_smul];exact h.1)
      exact hs.eq_hit.trans (congrArg (fun t => ((x.1.actual c).shot 1 (f.top x) |>.1,
        (0,t-1))) h.value)
    rw [he]
    exact hu

end Shot

theorem open_near (f : Shot w c v a J) (g : Shot w c v (-a) J) (L : ℝ) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → L < f.top x ∧
      ((x.1.actual c).openTurn (f.top x) ↔ Both f g x) ∧
      ((x.1.actual c).passes (f.top x) ↔ (x.1.actual c).openTurn (f.top x)) := by
  filter_upwards [f.high L,both_near f g,f.transverse,(swap_t a).eventually g.transverse]
    with x hr hb hf hg hm ht
  have hh : Both f g x → (x.1.actual c).openTurn (f.top x) := by
    intro h
    refine ⟨(hr hm ht).2,hf h.left,trans_rev ?_⟩
    rw [← Settings.flip_actual,← h.same_top]
    exact hg h.right
  exact ⟨(hr hm ht).1,⟨fun h => (hb hm ht).1.mp h.passes,hh⟩,
    ⟨fun h => hh ((hb hm ht).1.mp h),fun h => h.passes⟩⟩

lemma exact_center (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → (x.1.actual c).phaseDefect = 0 →
      x.1.δ = 0 → (x.1.actual c).passes (f.top x) →
      (x.1.actual c).f (f.top x) = 0 ∧ ∀ d, (x.1.actual c).D d =ᶠ[𝓝 (f.top x)] fun _ => 0 := by
  have ht := ((actual_c (r := 1) c).continuous.tendsto (atLimit a (-1)))
  rw [actual_limit] at ht
  filter_upwards [open_near f g 4,continuousAt_fst.eventually (ht.eventually center_near)]
    with x ho he hm ht hp hd h
  have hi := he hp hd _ (ho hm ht).1.le ((ho hm ht).2.2.mp h)
  exact ⟨sub_eq_zero.mpr hi.self_of_nhds,test_zero hi⟩

end CrossZero.UpperArc.Peak
