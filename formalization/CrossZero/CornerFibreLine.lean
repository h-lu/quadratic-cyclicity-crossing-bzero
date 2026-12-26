module

public import CrossZero.CornerRigidity

@[expose] public section

/-! At the genuine saddle the incoming fibre agrees with the
invariant line all the way to the fixed entry level. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (8+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}


abbrev root := Triangle.start 1 0 0
def along (r : Frame c) (p : Settings) (τ l t : ℝ) :=
  defect τ l (r.back (site t (p,-τ))).2

lemma root_curve (g : Graph c) (h : Triangle c p τ β l) :
    g.curve (p,-τ) = 0 := by
  simp only [Graph.curve,H,Equator.force,Peak.n,Peak.d,h.drift,h.high]
  ring

lemma along_jet (ho : Triangle c p τ β l)
    (he : (r.back (site t (p,-τ))).1 = p)
    (hj : Jet r.back (site t (p,-τ)) (r.g.model (site t (p,-τ))) (field c (r.back (site t (p,-τ))))) :
    Jet (along r p τ l) t (-r.g.decay (p,-τ)*t)
      (coeff c p τ l (r.back (site t (p,-τ))).2 * along r p τ l t) := by
  have ha := Jet.identity t (-r.g.decay (p,-τ)*t)
  have hb : Jet (fun u => site u (p,-τ)) t (-r.g.decay (p,-τ)*t) (r.g.model (site t (p,-τ))) :=
    ((Jet.const _ _ p).prod ((Jet.const _ _ (-τ)).prod ha.neg)).change (by
      simp [site,Graph.model,root_curve r.g ho])
  have hf := (hj.comp (f := fun u => site u (p,-τ)) (x := t) hb).snd
  rw [show field c (r.back (site t (p,-τ))) = field c (p,(r.back (site t (p,-τ))).2)
    from congrArg (field c) (Prod.ext he rfl)] at hf
  exact (cojet ho _).comp (f := fun u => (r.back (site u (p,-τ))).2) (x := t) hf

def Covers (r : Frame c) (x : Triangle.Info × ℝ) : Prop :=
  let y := site x.2 (x.1.1,-x.1.2.1)
  Jet r.back y (r.g.model y) (field c (r.back y)) ∧
  (r.back y).1 = x.1.1 ∧
  (r.back y).2.1 = -x.1.2.1*Real.exp (-(r.f.b (r.back y)).1) ∧
  0 < r.g.decay (x.1.1,-x.1.2.1) +
    2*coeff c x.1.1 x.1.2.1 x.1.2.2.2 (r.back y).2

lemma covers (r : Frame c) : ∀ᶠ x in 𝓝 (root,0), Covers r x := by
  let Y (x : Triangle.Info × ℝ) := site x.2 (x.1.1,-x.1.2.1)
  have h0 : Y (root,0) = zeroX := by simp [Y,site,root,Triangle.start,origin,zeroX]
  have hy : ContinuousAt Y (root,0) := by unfold Y site; fun_prop
  have hb := r.back_c.continuousAt
  rw [← h0] at hb
  have hc : ContinuousAt (fun x : Triangle.Info × ℝ => r.g.decay (x.1.1,-x.1.2.1) +
      2*coeff c x.1.1 x.1.2.1 x.1.2.2.2 (r.back (Y x)).2) (root,0) := by
    have hv := hb.comp (f := Y) hy
    have hd := r.g.decay_c.continuous
    have ht := (C_c (r := 1) c).continuous
    unfold coeff Settings.m
    fun_prop
  have hp : 0 < r.g.decay (root.1,-root.2.1) +
      2*coeff c root.1 root.2.1 root.2.2.2 (r.back (Y (root,0))).2 := by
    rw [h0,r.back0]
    change 0 < r.g.decay (origin,-0)+2*coeff c origin 0 0 (0,0)
    rw [neg_zero,show r.g.decay (origin,0) = 1 from r.g.decay_tip]
    simp [coeff]
  have ht := hy.tendsto
  rw [h0] at ht
  filter_upwards [ht.eventually r.law,ht.eventually r.factors,hc.eventually (lt_mem_nhds hp)]
    with x hx he hn
  exact ⟨hx,he.1,he.2.1,hn⟩

end Left
end CrossZero.UpperArc.Corner
