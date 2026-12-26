module

public import CrossZero.DoubleVelocity

@[expose] public section

/-! Exact projection onto the invariant boundary equation. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

def along (_ : ℝ) : ℝ := 1
def translate (z : Plane) := z.1 + z.2
def rates (c : ℝ) (x : Lift) := (-rate c x,(1:ℝ))
def box := Icc (-1:ℝ) 1

lemma compact_rates (c : ℝ) : Rates (rates c) along translate box (15+2) := by
  refine ⟨fun y _ => (rate_c c y 16).neg.prodMk contDiffAt_const,
    fun _ _ => contDiffAt_const,fun _ _ => contDiffAt_fst.add contDiffAt_snd,
    fun y _ => add_zero y,?_⟩
  intro y _
  filter_upwards with x
  simp [rates,rate_zero]

lemma action : Action along translate box := by
  intro y _
  filter_upwards with q
  refine ⟨add_zero _,fun a b => ?_⟩
  have hi := Jet.identity q (a • along q.1,b)
  exact (hi.fst.add hi.snd).change (by simp [along])

def field (c : ℝ) (x : Bundle) : Bundle := (0,x.2.1,F c x)
structure Retraction (c : ℝ) where
  P : Bundle → ℝ
  pc : ContDiffAt ℝ 16 P zeroX
  base : ∀ p u, P (p,0,u) = u
  law : ∀ᶠ x in 𝓝 zeroX, Jet P x (field c x) (F c (x.1,0,P x))

def scaledX (κ : ℝ) (x : Bundle) : Lift := (par κ x.1,coord κ x.2.2,x.2.1)
def retract (κ : ℝ) (A : Lift → Plane) (x : Bundle) :=
  1+κ*project translate A (scaledX κ x)

lemma scaled_jet (c : ℝ) (hκ : 0 < κ) (x : Bundle) :
    Jet (scaledX κ) x (field c x) ((-1:ℝ) • velocity (rates c) along (scaledX κ x)) := by
  have hi := Jet.identity x (field c x)
  have hp := (Jet.const x (field c x) κ).prod ((Jet.const x (field c x) κ⁻¹).smul
    (hi.fst.sub (Jet.const x (field c x) baseP)))
  have hu := (hi.snd.snd.sub (Jet.const x (field c x) 1)).div
    (Jet.const x (field c x) κ) hκ.ne'
  refine (hp.prod (hu.prod hi.snd.fst)).change ?_
  have hr := rate_eq c hκ x.1 x.2.1 (coord κ x.2.2)
  rw [coord_eq hκ] at hr
  simp only [field,scaledX,velocity,rates,along,Prod.smul_mk,smul_eq_mul,neg_mul,one_mul,
    mul_one,neg_neg,zero_smul,smul_zero,zero_add,_root_.sub_zero,mul_zero,
    Prod.mk.injEq,and_true]
  rw [← hr]
  field_simp
  exact ⟨rfl,trivial⟩

lemma retract_jet {A : Lift → Plane} (hκ : 0 < κ) {x : Bundle}
    (hj : Jet (change translate A) (scaledX κ x)
      (velocity (rates c) along (scaledX κ x))
      (velocity (reduced (rates c)) along (change translate A (scaledX κ x)))) :
    Jet (retract κ A) x (field c x) (F c (x.1,0,retract κ A x)) := by
  have hd := (UpperArc.jet_scale hj.snd.fst (-1)).comp (scaled_jet c hκ x)
  refine ((Jet.const x (field c x) 1).add (hd.scalar κ)).change ?_
  simp only [smul_eq_mul,velocity,along,change,reduced,rates,neg_mul,one_mul,mul_one,
    neg_neg,zero_add]
  exact rate_eq c hκ x.1 0 (project translate A (scaledX κ x))

theorem retraction (c : ℝ) : Nonempty (Retraction c) := by
  obtain ⟨A,hA⟩ := (compact_rates c).projection isCompact_Icc action
  have ht : Tendsto (fun r : ℝ => ((r,(0:Settings)),(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun r : ℝ => ((r,(0:Settings)),(0:ℝ))) 0 by fun_prop)
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually (eventually_eventually_nhds.mpr hA.law)).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).exists
  change 0 < r at hr
  have hs : ContDiff ℝ 16 (scaledX r) := by unfold scaledX par coord;fun_prop
  have ha := (hA.smooth.comp hs).contDiffAt (x := zeroX)
  refine ⟨⟨retract r A,contDiffAt_const.add (contDiffAt_const.mul
    (hs.contDiffAt.snd.fst.add ha.fst)),?_,?_⟩⟩
  · intro p u
    simp only [retract,project,translate,scaledX,hA.on_base,Prod.fst_zero,add_zero,coord_eq hr]
  · have hh : Tendsto (fun x => ((scaledX r x).1,(scaledX r x).2.2))
        (𝓝 zeroX) (𝓝 ((r,0),0)) := by
      simpa [scaledX,par,zeroX] using
        (hs.continuous.continuousAt.fst.prodMk hs.continuous.continuousAt.snd.snd
          (x := zeroX)).tendsto
    have hb : ∀ᶠ x in 𝓝 zeroX, (scaledX r x).2.1 ∈ box :=
      hs.continuous.continuousAt.snd.fst.eventually
        (Icc_mem_nhds (by simp [scaledX,coord]) (by simp [scaledX,coord]))
    filter_upwards [hh.eventually h,hb] with x hx hy
    exact retract_jet hr (hx _ hy)

end CrossZero.UpperArc.Double
