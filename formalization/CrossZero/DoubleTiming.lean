module

public import CrossZero.DoubleFlight

@[expose] public section

/-! Invert the regular incoming clock exactly once. Both sides of
the double box will use the same inverse and hence the same turn. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}
open Retraction
namespace Sector
variable (g : Sector c κ) {U V : ℝ}

structure Timing where
  E : Family → ℝ
  smooth : ContDiffAt ℝ 16 E mark
  pos : 0 < E mark
  invert : ∀ᶠ x in 𝓝 mark, g.tag (x.1,x.2*E x) = x.2
  recover : ∀ᶠ x in 𝓝 mark, g.tag x*E (x.1,g.tag x) = x.2

theorem timing : Nonempty g.Timing := by
  let H (x : Family × ℝ) := g.tag (x.1.1,x.2)-x.1.2
  have hc : ContDiffAt ℝ 16 H (mark,0) :=
    (g.tag_c.comp (mark,0) (f := fun x : Family × ℝ => (x.1.1,x.2))
      (by fun_prop)).sub contDiffAt_fst.snd
  have hd : HasDerivAt (fun t => H (mark,t)) (g.gain mark) 0 := by
    have he := (lastD_eq (n := 15) g.gain_c)
    change HasDerivAt (fun t => g.gain (mark.1,t)) _ 0 at he
    refine ((((hasDerivAt_id' (0:ℝ)).mul he).sub_const mark.2).congr_deriv ?_)
    simp [mark]
  obtain ⟨T,ht,htc,he,hu⟩ := implicit_finite (n := 16) (by decide)
    hc (sub_eq_zero.mpr g.tag0) hd g.gain_pos.ne'
  let G (x : Family) := g.gain (x.1,T x)
  have eg : G mark = g.gain mark := by unfold G;rw [ht]
  have hg : ContDiffAt ℝ 16 G mark := by
    have hs : ContDiffAt ℝ 16 g.gain (mark.1,T mark) := by rw [ht];exact g.gain_c
    exact hs.comp _ (f := fun x : Family => (x.1,T x)) (contDiffAt_fst.prodMk htc)
  have hp := eg.trans_gt g.gain_pos
  have hi : ∀ᶠ x in 𝓝 mark, x.2*(G x)⁻¹ = T x ∧ g.tag (x.1,x.2*(G x)⁻¹) = x.2 := by
    filter_upwards [he,hg.continuousAt.eventually (lt_mem_nhds hp)] with x hx hr
    have hh : g.tag (x.1,T x) = x.2 := sub_eq_zero.mp hx
    have ht' : x.2*(G x)⁻¹ = T x :=
      (div_eq_mul_inv x.2 (G x)).symm.trans ((div_eq_iff hr.ne').mpr hh.symm)
    exact ⟨ht',by rw [ht',hh]⟩
  refine ⟨⟨fun x => (G x)⁻¹,hg.inv hp.ne',inv_pos.mpr hp,hi.mono (fun _ h => h.2),?_⟩⟩
  have hq : Tendsto (fun x : Family => (x.1,g.tag x)) (𝓝 mark) (𝓝 mark) := by
    simpa only [g.tag0] using (continuousAt_fst.prodMk g.tag_c.continuousAt).tendsto
  filter_upwards [hq.eventually hi,(hq.prodMk_nhds continuousAt_snd.tendsto).eventually hu]
    with x hi hx
  exact hi.1.trans (hx.mp (sub_self _))

namespace Timing
variable {g} (d : g.Timing)
def τ (x : Family) := x.2*d.E x
def velocity (x : Family) := d.E x+x.2*lastD d.E x

lemma τ_c : ContDiffAt ℝ 16 d.τ mark := contDiffAt_snd.mul d.smooth
@[simp] lemma τ0 (p : Settings) : d.τ (p,0) = 0 := zero_mul _
lemma velocity_c : ContDiffAt ℝ 15 d.velocity mark :=
  (d.smooth.of_le (by norm_num)).add (contDiffAt_snd.mul (lastD_smooth (n := 15) d.smooth))

lemma rate : ∀ᶠ x in 𝓝 mark, 0 < d.velocity x ∧
    HasDerivAt (fun t => d.τ (x.1,t)) (d.velocity x) x.2 := by
  have hp : 0 < d.velocity mark := by
    rw [velocity,show mark.2 = 0 from rfl,zero_mul,add_zero];exact d.pos
  filter_upwards [d.velocity_c.continuousAt.eventually (lt_mem_nhds hp),
    d.smooth.eventually (by simp)] with x hx hc
  exact ⟨hx,((hasDerivAt_id' x.2).mul (lastD_eq (n := 15) hc)).congr_deriv (by
    simp only [one_mul,velocity,Prod.mk.eta])⟩

lemma go (hc : 0 < c) :
    ∀ᶠ x in 𝓝 mark, 0 < x.1.m → 0 < x.2 →
    ∀ U ∈ Ioc 0 κ, ∀ w ∈ Icc (bound κ) (high κ), x.2 = U*g.B (x.1,w) →
    0 < d.τ x ∧ Above (x.1.actual c).field (upperTurn x.1.δ (top c (x.1,d.τ x)))
      (g.read x.1 U w) := by
  have ht : Tendsto (fun x : Family => (x.1,d.τ x)) (𝓝 mark) (𝓝 mark) := by
    simpa only [mark,d.τ0] using (continuousAt_fst.prodMk d.τ_c.continuousAt).tendsto
  filter_upwards [d.invert,ht.eventually (g.fly hc),
    d.smooth.continuousAt.eventually (lt_mem_nhds d.pos)] with x he hx hp hm hs U hU w hw h
  have hτ : 0 < d.τ x := mul_pos hs hp
  exact ⟨hτ,hx hm hτ _ hU _ hw (he.trans h)⟩

end Timing
end Sector
end CrossZero.UpperArc.Double
