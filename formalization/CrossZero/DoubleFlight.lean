module

public import CrossZero.DoubleSector
public import CrossZero.ReclockInterval

@[expose] public section

/-! Lifting the weight equation to genuine quadratic trajectories.
All angular points between the two specified cuts are checked. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}
open Retraction
namespace Sector
variable (g : Sector c κ) {U V : ℝ}

def Ready (p : Settings) :=
  Good c κ p g.B ∧ ∀ t ∈ Icc 0 κ, ∀ w ∈ Icc (start κ) (high κ), Valid g.toLens (p,t,w)

lemma ready : ∀ᶠ p in 𝓝 baseP, g.Ready p := g.good.and g.ok

def out (p : Settings) (t w : ℝ) := loc c p (t,g.U (p,t,w))
def read (p : Settings) (t w : ℝ) := original (c*p.m) (g.out p t w)

lemma pass {T : ℝ → ℝ} (hc : 0 < c) (hm : 0 < p.m)
    (hl : l < w) (hp : g.Ready p)
    (he : ∀ x ∈ Icc l w, x ∈ Icc (start κ) (high κ) ∧ 0 < D c p x ∧
      T x ∈ Ioc 0 κ ∧ HasDerivAt T (T x/D c p x) x) :
    Above (p.actual c).field (g.read p (T l) l) (g.read p (T w) w) := by
  let I (x : ℝ) : Bundle := (p,T x,x)
  let Z (x : ℝ) : Plane := (T x,g.U (I x))
  let G (x : ℝ) := grow c p (T x) (g.U (I x))
  let α (x : ℝ) := (D c p x)⁻¹ / G x
  have hh (x) (hx : x ∈ Icc l w) : safe c p (T x) ∧ 0 < T x ∧ 0 < α x ∧
      ContinuousAt (fun x => α x*(slope c p*T x)*(c*p.m)) x ∧
      HasDerivAt Z (α x • rhs c p (Z x)) x := by
    obtain ⟨hi,hd,ht,ht'⟩ := he _ hx
    obtain ⟨hj,hs,hg,hg'⟩ := hp.2 _ (Ioc_subset_Icc_self ht) _ hi
    have hc' : HasDerivAt I ((D c p x)⁻¹ • drift c (I x)) x := by
      refine ((hasDerivAt_const x p).prodMk (ht'.prodMk (hasDerivAt_id' x))).congr_deriv ?_
      simp only [Retraction.drift,I,Prod.smul_mk,smul_zero,smul_eq_mul,inv_mul_cancel₀ hd.ne',
        div_eq_inv_mul]
    have ha : ContinuousAt α x :=
      ((D_cont c p x (hp.1.lp.trans (hp.1.low_lt.trans_le hi.1))).inv₀ hd.ne').div
        (hg'.comp (f := I) hc'.continuousAt) hg.ne'
    refine ⟨hs,ht.1,div_pos (inv_pos.mpr hd) hg,
      (ha.mul (continuousAt_const.mul ht'.continuousAt)).mul continuousAt_const,?_⟩
    have hu := ((UpperArc.jet_scale hj.snd (D c p x)⁻¹).along hc')
    refine hu.congr_deriv ?_
    change (D c p x)⁻¹ • (T x,Pole.move c p (T x) (g.U (I x))/G x) =
      ((D c p x)⁻¹/G x) • (T x*G x,Pole.move c p (T x) (g.U (I x)))
    change 0 < G x at hg
    simp only [Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
    constructor <;> field_simp
  let A (x : ℝ) := α x*(slope c p*T x)*(c*p.m)
  let γ (x : ℝ) := readOut c p (Z x)
  have ha (x) (hx : x ∈ Icc l w) : 0 < A x := by
    obtain ⟨hs,ht,hα,_⟩ := hh x hx
    exact mul_pos (mul_pos hα (mul_pos hs.1 ht)) (mul_pos hc hm)
  have hg (x) (hx : x ∈ Icc l w) : HasDerivAt γ (A x • (p.actual c).field.eval (γ x)) x := by
    obtain ⟨hs,ht,_,_,hz⟩ := hh x hx
    exact (Pole.read_jet hc hm hs.2.1 hs.1 ht (α x)).along hz
  obtain ⟨R,hR,η,hη,h₀,h₁,hu⟩ := reclock_Icc hl ha
    (fun x hx => (hh x hx).2.2.2.1.continuousWithinAt) hg
  refine ⟨R,hR,η,hη,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨s,hs,h,_⟩ := hu t ht
  obtain ⟨hs,ht,_⟩ := hh s hs
  rw [h]
  unfold γ readOut
  rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
  exact (lt_div_iff₀ (mul_pos hs.1 ht)).mpr hs.2.2

lemma transfer (hc : 0 < c) (hm : 0 < p.m) (hp : g.Ready p) (hl : start κ ≤ l)
    (hw : w ≤ high κ) (hh : l < w) (hu : U ∈ Ioc 0 κ)
    (hb : 0 < g.B (p,w)) (he : t*g.B (p,l) = U*g.B (p,w)) :
    Above (p.actual c).field (g.read p t l) (g.read p U w) := by
  have hw' : w ∈ Icc (start κ) (high κ) := ⟨hl.trans hh.le,hw⟩
  have hd := (hp.1.iff_pos hw').mp hb
  have hf := hp.1.falling hw' hd
  let T (x : ℝ) := U*g.B (p,w)/g.B (p,x)
  have h₁ : T l = t :=
    (div_eq_iff (hp.1.positive l ⟨hl,hh.le.trans hw⟩ (hd.mono hh.le)).ne').mpr he.symm
  have h₂ : T w = U := mul_div_cancel_right₀ _ hb.ne'
  rw [← h₁,← h₂]
  refine g.pass hc hm hh hp ?_
  intro x hx
  have hi : x ∈ Icc (start κ) (high κ) := ⟨hl.trans hx.1,hx.2.trans hw⟩
  have hx' := hd.mono hx.2
  have hv := hp.1.positive _ hi hx'
  have hG := hx'.pos (hp.1.low_lt.le.trans hi.1)
  have hlt := hf.antitoneOn ⟨hl.trans hx.1,hx.2⟩ (right_mem_Icc.mpr hw'.1) hx.2
  refine ⟨hi,hG,⟨div_pos (mul_pos hu.1 hb) hv,le_trans
    ((div_le_iff₀ hv).mpr (mul_le_mul_of_nonneg_left hlt hu.1.le)) hu.2⟩,?_⟩
  refine ((hasDerivAt_const x (U*g.B (p,w))).div (hp.1.slope hi hx') hv.ne').congr_deriv ?_
  unfold T
  field_simp
  ring

theorem fly (hc : 0 < c) :
    ∀ᶠ x in 𝓝 mark, 0 < x.1.m → 0 < x.2 →
    ∀ U ∈ Ioc 0 κ, ∀ w ∈ Icc (bound κ) (high κ), g.tag x = U*g.B (x.1,w) →
    Above (x.1.actual c).field (upperTurn x.1.δ (top c x)) (g.read x.1 U w) := by
  have hl : start κ < g.angle mark := by
    rw [g.angle0];unfold initial start;linarith [g.toFactor.pos]
  have hr : g.angle mark < bound κ := by
    rw [g.angle0];unfold initial bound;linarith [g.toFactor.pos]
  have hq := g.undo
  rw [← g.point0] at hq
  filter_upwards [g.enter.move,continuousAt_fst.eventually g.ready,
    g.point_c.continuousAt.eventually hq,g.angle_c.continuousAt.eventually (Ioo_mem_nhds hl hr),
    g.gain_c.continuousAt.eventually (lt_mem_nhds g.gain_pos)] with x hx hp he ha hg hm hs U hU w hw h
  have hb := pos_of_mul_pos_right (h ▸ mul_pos hs hg : 0 < U*g.B (x.1,w)) hU.1.le
  have ht : x.2*g.enter.R x*g.B (x.1,g.angle x) = U*g.B (x.1,w) := by
    rw [mul_assoc];exact h
  have hh := g.transfer hc hm hp ha.1.le hw.2 (ha.2.trans_le hw.1) hU hb ht
  change g.U (x.1,x.2*g.enter.R x,g.angle x) = g.enter.A x at he
  have hi : g.read x.1 (x.2*g.enter.R x) (g.angle x) =
      readOut c x.1 (x.2*g.enter.R x,g.enter.A x) := by
    rw [read,out,he];rfl
  rw [hi] at hh
  exact (hx hm hs).join hh

end Sector
end CrossZero.UpperArc.Double
