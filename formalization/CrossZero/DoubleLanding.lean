module

public import CrossZero.DoubleTiming
public import CrossZero.PoleLanding
public import CrossZero.EquatorMonotone
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! The limiting radial cut at a fixed positive U. Only the
outgoing half of the normalized angle is needed to compute
the derivative through the limiting double line. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r : ℝ} {g : Sector c κ} {d : g.Timing}

namespace Sector
variable (g)

structure Extent (U : ℝ) : Prop where
  pos : 0 < U
  small : U ≤ κ
  upper : U < 1
  smooth : ∀ t ∈ Icc 0 U, ∀ w ∈ Icc 1 (1+U), ContDiffAt ℝ 16 g.U (baseP,t,w)
  equal : ∀ t ∈ Icc 0 U, ∀ w ∈ Icc 1 (1+U), g.U (baseP,t,w) = w

theorem extent : ∀ᶠ U in 𝓝[>] (0:ℝ), g.Extent U := by
  have he : ∀ᶠ x in 𝓝 zeroX, 0 ≤ x.2.1 → 1 ≤ x.2.2 → g.U (baseP,x.2) = x.2.2 :=
    (show Tendsto (@Prod.snd Settings Plane) (𝓝 zeroX) (𝓝 (0,1)) from
      continuousAt_snd).eventually g.toLens.outgoing
  filter_upwards [small_box he,small_box (g.uc.eventually (by simp)),
    Ioo_mem_nhdsGT (lt_min one_pos g.toFactor.pos)] with U h he hU
  have hl : Icc 1 (1+U) ⊆ Icc (start U) (high U) := by
    unfold start high
    apply Icc_subset_Icc <;> linarith [hU.1]
  exact ⟨hU.1,(lt_of_lt_of_le hU.2 (min_le_right ..)).le,hU.2.trans_le (min_le_left ..),
    fun _ ht _ hw => he.self_of_nhds _ ht _ (hl hw),
    fun _ ht _ hw => h.self_of_nhds _ ht _ (hl hw) ht.1 hw.1⟩

def land (U : ℝ) (x : Family) := g.out x.1 U (1-x.2)
def aim (U : ℝ) (x : Family) : Bridge.Launch := (x.1,g.land U x)

variable {g}
namespace Extent
variable (e : g.Extent U)
include e

lemma reg : Regular 1 (Pole.Branch.height U) := by
  have hh : 0 < Pole.Branch.height U := div_pos (sub_pos.mpr e.upper) e.pos
  exact ⟨hh,by unfold UpperArc.base;positivity⟩

lemma point (u : ℝ) (hu : u ∈ Icc 0 U) :
    off 1 1 (g.land U (baseP,-u)) = -u/U := by
  have he := e.equal U (right_mem_Icc.mpr e.pos.le) (1- -u) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simp only [land,out,loc,he,show slope c baseP = 1 from slope_ref _ _,off,UpperArc.base]
  have hp := e.pos
  field_simp
  ring

lemma line : g.land U mark = UpperArc.line 1 1 (Pole.Branch.height U) := by
  have hu := e.equal U (right_mem_Icc.mpr e.pos.le) 1 (left_mem_Icc.mpr (by linarith [e.pos]))
  simp only [land,out,loc,_root_.sub_zero,hu,show slope c baseP = 1 from slope_ref _ _,
    UpperArc.line,UpperArc.base,Pole.Branch.height,one_mul,Prod.mk.injEq,and_true]
  have hp := e.pos
  field_simp
  ring

lemma land_c : ContDiffAt ℝ 16 (g.land U) mark := by
  have hu : ContDiffAt ℝ 16 g.U (mark.1,U,1-mark.2) := by
    rw [show 1-mark.2 = 1 from _root_.sub_zero _]
    exact e.smooth U (right_mem_Icc.mpr e.pos.le) 1 (left_mem_Icc.mpr (by linarith [e.pos]))
  have hv := hu.comp mark (f := fun x : Family => (x.1,U,1-x.2)) (by fun_prop)
  have hs := (slope_c c (-2) 16).comp mark (f := @Prod.fst Settings ℝ) contDiffAt_fst
  exact (hv.neg.div contDiffAt_const e.pos.ne').prodMk (contDiffAt_const.div
    (hs.mul contDiffAt_const) (by simp only [slope_ref,one_mul];exact e.pos.ne'))

lemma aim0 : g.aim U mark = Bridge.init (-2) 1 1 (Pole.Branch.height U) := Prod.ext rfl e.line
lemma aim_c : ContDiffAt ℝ 16 (g.aim U) mark := contDiffAt_fst.prodMk e.land_c

end Extent

structure Landing (g : Sector c κ) (b : Chart K (8+1)) (U v : ℝ) where
  R : Family → ℝ
  smooth : ContDiffAt ℝ 10 R mark
  value : R mark = 1
  positive : 0 < lastD R mark
  moves : ∀ᶠ x in 𝓝 mark, 0 < x.1.m →
    Above (x.1.actual c).field (g.read x.1 U (1-x.2)) (b.read c x.1 (x.1.m*R x) v)

theorem landing (h : g.Extent U) (q : Bridge.Passage b c v (-2) 1 1 (Pole.Branch.height U)) :
    Nonempty (g.Landing b U v) := by
  have hs := q.smooth
  have hm := q.moves
  rw [← h.aim0] at hs hm
  let L := q.L ∘ g.aim U
  have hc : ContDiffAt ℝ 10 L mark := hs.comp _ (h.aim_c.of_le (by norm_num))
  refine ⟨⟨L,hc,?_,?_,h.aim_c.continuousAt.eventually hm⟩⟩
  · rw [show L mark = q.L (g.aim U mark) from rfl,h.aim0,q.value]
  obtain ⟨A,hp,ha,hf⟩ := q.offset
  rw [← h.line] at hp ha hf
  let m (t : ℝ) := g.land U (baseP,-t)
  have he : m 0 = g.land U mark := by simp [m,mark]
  rw [← he] at hp ha hf
  have hm' : ContDiffAt ℝ 16 m 0 := by
    have hh : ContDiffAt ℝ 16 (g.land U) (baseP,-0) := by simpa [mark] using h.land_c
    exact hh.comp _ (f := fun t : ℝ => (baseP,-t)) (by fun_prop)
  have hd : DifferentiableAt ℝ (A ∘ m) 0 :=
    (ha.differentiableAt (by simp)).comp 0 (f := m) (hm'.differentiableAt (by norm_num))
  have hv := ((((hasDerivAt_id' (0:ℝ)).neg.div_const U).mul hd.hasDerivAt).const_add 1)
  have hl' : HasDerivAt (fun t : ℝ => L (baseP,-t)) (lastD L mark * -1) 0 := by
    have hh : HasDerivAt (fun t => L (baseP,t)) (lastD L mark) (-0) := by
      rw [neg_zero];exact lastD_eq (n := 9) hc
    exact hh.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hu := Equator.right_deriv hl'.differentiableAt hv (by
    filter_upwards [hm'.continuousAt.continuousWithinAt.tendsto.eventually hf,
      Ioo_mem_nhdsGT h.pos] with t ht hr
    change q.L (atLimit (-2) 1,m t) = 1+ -t/U*A (m t)
    rw [ht,show off 1 1 (m t) = -t/U from h.point _ (Ioo_subset_Icc_self hr)])
  rw [hl'.deriv] at hu
  simp only [Function.comp_apply,Pi.neg_apply,neg_zero,zero_div,zero_mul,add_zero,neg_div,neg_mul,mul_neg,mul_one] at hu
  linarith [mul_pos (one_div_pos.mpr h.pos) hp]

end Sector
end CrossZero.UpperArc.Double
