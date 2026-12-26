module

public import CrossZero.DoubleNormalize

@[expose] public section

/-! Inverse angle and the lifting equation, on a full neighbourhood. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}
open Retraction

structure Lens (c : ℝ) extends Retraction c where
  U : Bundle → ℝ
  uc : ContDiffAt ℝ 16 U zeroX
  one : U zeroX = 1
  right : ∀ᶠ x in 𝓝 zeroX, toRetraction.W (x.1,x.2.1,U x) = x.2.2
  left : ∀ᶠ x in 𝓝 zeroX, U (toRetraction.flatten x) = x.2.2

theorem lens (c : ℝ) : Nonempty (Lens c) := by
  obtain ⟨r⟩ := retraction c
  let L (x : Bundle × ℝ) := r.W (x.1.1,x.1.2.1,x.2) - x.1.2.2
  have hc : ContDiffAt ℝ 16 L (zeroX,1) :=
    (r.W_c.comp (zeroX,1) (f := fun x : Bundle × ℝ => (x.1.1,x.1.2.1,x.2))
      (by fun_prop)).sub contDiffAt_fst.snd.snd
  have hd : HasDerivAt (fun u => L (zeroX,u)) 1 1 := by
    simpa only [L,zeroX,r.W0] using (hasDerivAt_id' (1:ℝ)).sub_const 1
  obtain ⟨U,hU,hu,he,hi⟩ := implicit_finite (n := 16) (by decide) hc
    (by simp only [L,zeroX,r.W0,sub_self]) hd one_ne_zero
  refine ⟨⟨r,U,hu,hU,he.mono (fun _ hx => sub_eq_zero.mp hx),?_⟩⟩
  have ht : Tendsto (fun x => (r.flatten x,x.2.2)) (𝓝 zeroX) (𝓝 (zeroX,1)) := by
    simpa only [r.flatten0] using (r.flatten_c.continuousAt.prodMk continuousAt_snd.snd).tendsto
  filter_upwards [ht.eventually hi] with x hx
  exact hx.mp (sub_self _)

namespace Lens
variable (a : Lens c)
def lift (x : Bundle) : Bundle := (x.1,x.2.1,a.U x)
lemma lift_c : ContDiffAt ℝ 16 a.lift zeroX :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk a.uc)
@[simp] lemma lift0 : a.lift zeroX = zeroX := by rw [lift,a.one]
lemma lift_t : Tendsto a.lift (𝓝 zeroX) (𝓝 zeroX) := by
  simpa only [a.lift0] using a.lift_c.continuousAt.tendsto

lemma at_base : ∀ᶠ x in 𝓝 (baseP,(1:ℝ)), a.U (x.1,0,x.2) = x.2 / scale c x.1 := by
  have ht : Tendsto (fun x : Family => (x.1,(0:ℝ),x.2)) (𝓝 (baseP,1)) (𝓝 zeroX) :=
    (show ContinuousAt (fun x : Family => (x.1,(0:ℝ),x.2)) (baseP,1) by fun_prop)
  filter_upwards [ht.eventually a.right,continuousAt_fst.eventually (regul c (-2))] with x hx hh
  change a.W (x.1,0,a.U (x.1,0,x.2)) = x.2 at hx
  rw [a.W_base,mul_comm] at hx
  exact (eq_div_iff (mul_pos hh.1 hh.2.2.1).ne').mpr hx

lemma outgoing : ∀ᶠ z in 𝓝 ((0:ℝ),(1:ℝ)), 0 ≤ z.1 → 1 ≤ z.2 → a.U (baseP,z) = z.2 := by
  have ht : Tendsto (fun z => (baseP,z)) (𝓝 ((0:ℝ),(1:ℝ))) (𝓝 zeroX) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually a.left,a.W_out] with z hz he ht hu
  simpa only [flatten,he ht hu,Prod.mk.eta] using hz

lemma lifting : ∀ᶠ x in 𝓝 zeroX, Jet a.lift x (drift c x) (field c (a.lift x)) := by
  have hl : (fun x => a.lift (a.flatten x)) =ᶠ[𝓝 zeroX] id := by
    filter_upwards [a.left] with x hx
    exact Prod.ext rfl (Prod.ext rfl hx)
  filter_upwards [a.lift_t.eventually (eventually_eventually_nhds.mpr hl),
    a.lift_t.eventually a.projected,a.right,a.lift_c.eventually (by simp)]
    with x hh hj he hc
  have hid : a.flatten (a.lift x) = x := Prod.ext rfl (Prod.ext rfl he)
  have hd : DifferentiableAt ℝ a.lift (a.flatten (a.lift x)) := by
    rw [hid];exact hc.differentiableAt (by simp)
  have hk := (Jet.of_has hd.hasFDerivAt _).comp hj
  have hu := hk.eq
  change (fun y => a.lift (a.flatten y)) =ᶠ[𝓝 (a.lift x)] id at hh
  rw [hh.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,hid] at hu
  exact ⟨hc.differentiableAt (by simp),hu.symm⟩

lemma good : ∀ᶠ x in 𝓝 zeroX, Jet a.lift x (drift c x) (field c (a.lift x)) ∧
    safe c x.1 x.2.1 ∧ 0 < grow c x.1 x.2.1 (a.U x) ∧
    ContinuousAt (fun y : Bundle => grow c y.1 y.2.1 (a.U y)) x := by
  have hs : ContDiffAt ℝ 16 (fun x : Bundle => slope c x.1) zeroX :=
    (slope_c c (-2) 16).comp zeroX (f := @Prod.fst Settings Plane) contDiffAt_fst
  have hg : ContDiffAt ℝ 16 (fun y : Bundle => grow c y.1 y.2.1 (a.U y)) zeroX := by
    have hu := a.uc
    unfold grow Peak.d Settings.m Settings.δ
    fun_prop
  filter_upwards [a.lifting,(continuousAt_fst.prodMk continuousAt_snd.fst).eventually
      (safe_near c (-2)),hg.continuousAt.eventually (lt_mem_nhds (a := 0)
        (by simp only [a.one];simp [baseP])),hg.eventually (by simp)]
    with x hx he hp hc
  exact ⟨hx,he,hp,hc.continuousAt⟩

end Lens
end CrossZero.UpperArc.Double
