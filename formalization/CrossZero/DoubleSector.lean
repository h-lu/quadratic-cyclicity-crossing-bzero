module

public import CrossZero.DoubleInverse
public import CrossZero.DoubleFactor

@[expose] public section

/-! A common box for the true flow, the projected flow, and its
inverse. At the entry the angle is strictly before the double root. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}
open Retraction

lemma small_box {P : Bundle → Prop} (h : ∀ᶠ x in 𝓝 zeroX, P x) :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 baseP, ∀ t ∈ Icc 0 κ,
      ∀ w ∈ Icc (start κ) (high κ), P (p,t,w) := by
  obtain ⟨e,he,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (half_pos he)] with κ hκ
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨e,he,fun p hp t ht w hw => hh ?_⟩
  simp only [zeroX,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at hp ⊢
  unfold start high at hw
  refine ⟨hp,?_,?_⟩ <;> constructor <;> linarith [hκ.2,ht.1,ht.2,hw.1,hw.2]

def Valid (a : Lens c) (x : Bundle) :=
  Jet a.lift x (drift c x) (field c (a.lift x)) ∧ safe c x.1 x.2.1 ∧
    0 < grow c x.1 x.2.1 (a.U x) ∧ ContinuousAt (fun y : Bundle => grow c y.1 y.2.1 (a.U y)) x

def initial (κ : ℝ) := 1-κ
def bound (κ : ℝ) := 1-κ/2
abbrev mark : Family := (baseP,0)

structure Sector (c κ : ℝ) extends Lens c, Factor c κ where
  enter : Intro c (-2) (initial κ)
  ok : ∀ᶠ p in 𝓝 baseP, ∀ t ∈ Icc 0 κ, ∀ w ∈ Icc (start κ) (high κ),
    Valid toLens (p,t,w)
  wc : ContDiffAt ℝ 16 toRetraction.W (baseP,0,initial κ)
  undo : ∀ᶠ x in 𝓝 (baseP,(0:ℝ),initial κ), toLens.U (toRetraction.flatten x) = x.2.2

lemma ray : Ray (-2) 1 1 := ⟨one_pos,by norm_num [cubic]⟩

theorem sector (hc : 0 < c) : ∃ κ, Nonempty (Sector c κ) := by
  obtain ⟨a⟩ := lens c
  have ht : Tendsto (fun κ : ℝ => (baseP,(0:ℝ),initial κ)) (𝓝[>] 0) (𝓝 zeroX) := by
    have hh : ContinuousAt (fun κ : ℝ => (baseP,(0:ℝ),initial κ)) 0 := by unfold initial;fun_prop
    simpa [initial,zeroX] using (hh.continuousWithinAt (s := Ioi 0)).tendsto
  obtain ⟨κ,hf,hh,hw,he⟩ := ((factors c).and ((small_box (P := Valid a) a.good).and
    ((ht.eventually (a.W_c.eventually (by simp))).and
      (ht.eventually (eventually_eventually_nhds.mpr a.left))))).exists
  obtain ⟨b⟩ := hf
  have hp : 0 < initial κ := by
    have h := b.lp
    unfold low at h
    unfold initial;linarith
  have hi : initial κ < 1/1 := by rw [div_one];exact sub_lt_self _ b.pos
  obtain ⟨i⟩ := intro_arc hc (clear_below ray le_rfl hp.le hi) hp
  exact ⟨κ,⟨⟨a,b,i,hh,hw,he⟩⟩⟩

namespace Sector
variable (g : Sector c κ)

def point (x : Family) : Bundle := (x.1,x.2*g.enter.R x,g.enter.A x)
def angle (x : Family) := g.W (g.point x)
def gain (x : Family) := g.enter.R x*g.B (x.1,g.angle x)
def tag (x : Family) := x.2*g.gain x

lemma point0 : g.point mark = (baseP,0,initial κ) := by
  have hh : g.enter.A mark = initial κ := g.enter.a0
  simp only [point,hh,zero_mul]

lemma angle0 : g.angle mark = initial κ := by rw [angle,g.point0,g.W0]
lemma point_c : ContDiffAt ℝ 16 g.point mark :=
  contDiffAt_fst.prodMk ((contDiffAt_snd.mul g.enter.rc).prodMk g.enter.ac)
lemma angle_c : ContDiffAt ℝ 16 g.angle mark := by
  have hh := g.wc
  rw [← g.point0] at hh
  exact hh.comp _ g.point_c
lemma gain_c : ContDiffAt ℝ 16 g.gain mark :=
  g.enter.rc.mul (g.smooth.contDiffAt.comp _ (f := fun x : Family => (x.1,g.angle x))
    (contDiffAt_fst.prodMk g.angle_c))
lemma tag_c : ContDiffAt ℝ 16 g.tag mark := contDiffAt_snd.mul g.gain_c
lemma tag0 : g.tag mark = 0 := zero_mul _
lemma gain_pos : 0 < g.gain mark := by
  rw [gain,g.angle0]
  exact mul_pos g.enter.rp (g.toFactor.enter (by unfold initial start;constructor <;> linarith [g.toFactor.pos]))

end Sector
end CrossZero.UpperArc.Double
