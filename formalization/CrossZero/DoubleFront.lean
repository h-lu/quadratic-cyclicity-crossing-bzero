module

public import CrossZero.DoublePatch

@[expose] public section

/-! Front chart, in coordinate y = 1-w at a fixed radial cut.
The rate vanishes at a stop, but its scaled logarithmic derivative
is smooth across the same stop. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
namespace Sector.Landing
variable (h : g.Landing b U v) (d)

def tag (g : Sector c κ) (U : ℝ) (x : Family) := U*g.B (x.1,1-x.2)
def clock {c : ℝ} (x : Family) := D c x.1 (1-x.2)
def ratio (x : Family) := lastD h.R x / h.R x
def rate (x : Family) := clock (c := c) x * h.ratio x
def logRatio (x : Family) := log (h.ratio x)
def change (x : Family) := lastD (clock (c := c)) x + clock (c := c) x * lastD h.logRatio x

lemma rate_c : ContDiffAt ℝ 9 h.ratio mark :=
  (lastD_smooth (n := 9) h.smooth).div (h.smooth.of_le (by norm_num)) (by rw [h.value];norm_num)
lemma ratio_pos : 0 < h.ratio mark := div_pos h.positive (h.value.trans_gt one_pos)
lemma log_c : ContDiffAt ℝ 9 h.logRatio mark := h.rate_c.log h.ratio_pos.ne'

lemma clock_c : ContDiffAt ℝ 10 (clock (c := c)) mark := by
  have he : ContDiffAt ℝ 10 (fun x : Family => D c x.1 x.2) (mark.1,1-mark.2) := by
    rw [show 1-mark.2 = 1 from _root_.sub_zero _]
    exact D_c c one_pos 10
  exact he.comp _ (f := fun x : Family => (x.1,1-x.2)) (by fun_prop)

lemma clock0 : clock (c := c) mark = 0 := by simp [clock,D_ref c one_pos,f]

lemma clock_d : lastD (clock (c := c)) mark = 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).const_sub 1
  have he := ((hd.sub_const 1).pow 2).div hd (by simp)
  have hh : HasDerivAt (fun t => clock (c := c) (baseP,t)) 0 0 := by
    refine (he.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht
    exact D_ref c (sub_pos.mpr ht)
  exact hh.deriv

lemma change_c : ContDiffAt ℝ 8 h.change mark :=
  ((lastD_smooth (n := 9) clock_c).of_le (by norm_num)).add
    ((clock_c.of_le (by norm_num)).mul (lastD_smooth (n := 8) h.log_c))

lemma motion : ∀ᶠ x in 𝓝 mark, 0 < clock (c := c) x →
    0 < h.R x ∧ Motion (fun t => clock (c := c) (x.1,t))
      (fun t => h.R (x.1,t)) (fun t => h.rate (x.1,t)) x.2 ∧
    HasDerivAt (fun t => log (h.rate (x.1,t))) (h.change x/clock (c := c) x) x.2 := by
  have hc := clock_c (c := c)
  filter_upwards [h.smooth.eventually (by simp),h.log_c.eventually (by simp),
    h.smooth.continuousAt.eventually (lt_mem_nhds (h.value.trans_gt one_pos)),
    h.rate_c.eventually (by simp),h.rate_c.continuousAt.eventually (lt_mem_nhds h.ratio_pos),
    hc.eventually (by simp)] with x hr hl hp ha hh hc hm
  refine ⟨hp,⟨hm,mul_pos hm hh,?_⟩,?_⟩
  · refine (lastD_eq (n := 9) hr).congr_deriv ?_
    change lastD h.R x = h.R x*h.rate x/clock (c := c) x
    unfold rate ratio;field_simp
  · have hd := ((lastD_eq (n := 9) hc).log hm.ne').add (lastD_eq (n := 8) hl)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change lastD (clock (c := c)) x/clock (c := c) x + lastD h.logRatio x = _
      unfold change;field_simp
    · have he : ContinuousAt (fun t : ℝ => (x.1,t)) x.2 := by fun_prop
      filter_upwards [he.eventually (hc.continuousAt.eventually (lt_mem_nhds hm)),
        he.eventually (ha.continuousAt.eventually (lt_mem_nhds hh))] with t ht hu
      exact log_mul ht.ne' hu.ne'

lemma tag_c (g : Sector c κ) (U : ℝ) : ContDiff ℝ 16 (tag g U) :=
  contDiff_const.mul (g.smooth.comp (f := fun x : Family => (x.1,1-x.2)) (by fun_prop))
lemma tag0 (g : Sector c κ) (U : ℝ) : tag g U mark = 0 := by
  simp only [tag,show 1-mark.2 = 1 from _root_.sub_zero _,g.toFactor.zero,mul_zero]

lemma tag_d (g : Sector c κ) (hU : 0 < U) :
    ∀ᶠ x in 𝓝 mark, 0 < tag g U x →
      0 < clock (c := c) x ∧ HasDerivAt (fun t => tag g U (x.1,t))
        (tag g U x / clock (c := c) x) x.2 := by
  have he : ∀ᶠ x in 𝓝 mark, 1-x.2 ∈ Icc (start κ) (high κ) :=
    (show ContinuousAt (fun x : Family => 1-x.2) mark by fun_prop).eventually (Icc_mem_nhds
      (by change start κ < 1-0;rw [_root_.sub_zero];exact g.toFactor.start_lt) (by change 1-0 < high κ;rw [_root_.sub_zero];exact g.toFactor.high_gt))
  filter_upwards [he,continuousAt_fst.eventually g.good] with x hx hg ht
  have hb := pos_of_mul_pos_right ht hU.le
  have hd := (hg.iff_pos hx).mp hb
  have hh := (hg.slope hx hd).comp x.2 ((hasDerivAt_id' x.2).const_sub 1)
  refine ⟨hd.pos (hg.low_lt.le.trans hx.1),(hh.const_mul U).congr_deriv ?_⟩
  unfold tag clock
  ring

def patch (hc : 0 < c) (hU : g.Extent U) : Patch d b v 0 where
  tag := tag g U
  R := h.R
  M := clock (c := c)
  J := h.rate
  H := h.change
  tc := (tag_c g U).contDiffAt.of_le (by norm_num)
  rc := h.smooth
  jc := (clock_c.of_le (by norm_num)).mul h.rate_c
  hc := h.change_c
  zero := tag0 _ _
  label := (h.value.trans_gt one_pos).le
  law := by
    have hf : Tendsto (fun x : Family => (x.1,tag g U x)) (𝓝 mark) (𝓝 mark) := by
      simpa only [tag0] using (continuousAt_fst.prodMk
        ((tag_c g U).continuous.continuousAt (x := mark))).tendsto
    have he : ∀ᶠ x in 𝓝 mark, 1-x.2 ∈ Icc (bound κ) (high κ) :=
      (show ContinuousAt (fun x : Family => 1-x.2) mark by fun_prop).eventually (Icc_mem_nhds
        (by change bound κ < 1-0;rw [_root_.sub_zero];exact sub_lt_self _ (half_pos g.toFactor.pos)) (by change 1-0 < high κ;rw [_root_.sub_zero];exact g.toFactor.high_gt))
    filter_upwards [tag_d g hU.pos,h.motion,h.moves,hf.eventually (d.go hc),he]
      with x ht hm hq hg hw hp
    obtain ⟨h₁,h₂⟩ := ht hp
    obtain ⟨h₃,h₄,h₅⟩ := hm h₁
    exact ⟨h₃,h₂,h₄,h₅,fun hh => (hg hh hp U ⟨hU.pos,hU.small⟩ _ hw rfl).2.join (hq hh)⟩

end Sector.Landing
end CrossZero.UpperArc.Double
