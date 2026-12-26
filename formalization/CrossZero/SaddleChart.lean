module

public import CrossZero.Separatrices

@[expose] public section

/-! Invert the coordinates formed by distances to the two separatrices. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem implicit_finite {n : ℕ} (hn : 1 ≤ n) {F : E × ℝ → ℝ} {x : E} {T v : ℝ}
    (hc : ContDiffAt ℝ n F (x,T)) (he : F (x,T) = 0)
    (hd : HasDerivAt (fun t => F (x,t)) v T) (hv : v ≠ 0) :
    ∃ τ : E → ℝ, τ x = T ∧ ContDiffAt ℝ n τ x ∧
      (∀ᶠ p in 𝓝 x, F (p,τ p) = 0) ∧
      (∀ᶠ z in 𝓝 (x,T), F z = 0 ↔ τ z.1 = z.2) := by
  have hin : HasFDerivAt (fun t : ℝ => (x,t)) (ContinuousLinearMap.inr ℝ E ℝ) T :=
    ((hasFDerivAt_const x T).prodMk (hasFDerivAt_id T)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have hi : (fderiv ℝ F (x,T) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    have hu : (1:WithTop ℕ∞) ≤ n := by exact_mod_cast hn
    exact (((hc.differentiableAt (zero_lt_one.trans_le hu).ne').hasFDerivAt.comp T hin).hasDerivAt.unique hd).trans_ne hv
  have hn : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · simpa only [he] using hc.eventually_apply_implicitFunction hn hi
  · simpa only [he] using hc.eventually_apply_eq_iff_implicitFunction hn hi


abbrev State := Params × ℝ × ℝ
def source (d : ℝ) : State := (ref d,-rad d,0)
def origin (d : ℝ) : State := (ref d,0,0)

variable {d : ℝ}
namespace Curves
variable (c : Curves d)

lemma f0 : c.f (ref d,0) = -rad d := by
  simpa only [c.v0,c.x0] using c.fe (ref d)
lemma g0 : c.g (ref d,-rad d) = 0 := by
  simpa only [c.v0,c.x0] using c.ge (ref d)

def U (z : State) := z.2.1 - c.f (z.1,z.2.2)
def W (z : State) := z.2.2 - c.g (z.1,z.2.1)
def rect (z : State) : State := (z.1,c.U z,c.W z)

@[simp] lemma rect_source : c.rect (source d) = origin d := by
  simp [source,origin,rect,U,W,c.g0,c.f0]

lemma rectC : ContDiffAt ℝ 12 c.rect (source d) := by
  have hf : ContDiffAt ℝ 12 (fun z : State => c.f (z.1,z.2.2)) (source d) :=
    c.fc.comp _ (f := fun z : State => (z.1,z.2.2)) (by fun_prop)
  have hg : ContDiffAt ℝ 12 (fun z : State => c.g (z.1,z.2.1)) (source d) :=
    c.gc.comp _ (f := fun z : State => (z.1,z.2.1)) (by fun_prop)
  unfold rect U W; fun_prop

lemma rectT : Tendsto c.rect (𝓝 (source d)) (𝓝 (origin d)) := by
  rw [← c.rect_source]
  exact c.rectC.continuousAt

end Curves

structure Chart (d : ℝ) extends Curves d where
  xx : State → ℝ
  vv : State → ℝ
  xx0 : xx (origin d) = -rad d
  vv0 : vv (origin d) = 0
  xxc : ContDiffAt ℝ 12 xx (origin d)
  vvc : ContDiffAt ℝ 12 vv (origin d)
  right : ∀ᶠ z in 𝓝 (origin d), toCurves.rect (z.1,xx z,vv z) = z
  left : ∀ᶠ z in 𝓝 (source d), xx (toCurves.rect z) = z.2.1 ∧ vv (toCurves.rect z) = z.2.2

set_option maxHeartbeats 600000 in
theorem chart (c : Curves d) : Nonempty (Chart d) := by
  let F : State × ℝ → ℝ := fun z =>
    z.2 - c.g (z.1.1,z.1.2.1 + c.f (z.1.1,z.2)) - z.1.2.2
  have hf : ContDiffAt ℝ 12 (fun z : State × ℝ => c.f (z.1.1,z.2)) (origin d,0) :=
    c.fc.comp _ (f := fun z : State × ℝ => (z.1.1,z.2)) (by fun_prop)
  have hc : ContDiffAt ℝ 12 F (origin d,0) := by
    have hcg : ContDiffAt ℝ 12 c.g ((origin d).1, (origin d).2.1+c.f ((origin d).1,0)) := by
      simpa [origin,c.f0] using c.gc
    exact (contDiffAt_snd.sub (hcg.comp _ (f := fun z : State × ℝ =>
      (z.1.1,z.1.2.1 + c.f (z.1.1,z.2))) (by fun_prop))).sub (by fun_prop)
  have he : F (origin d,0) = 0 := by simp [F,origin,c.f0,c.g0]
  have hd : HasDerivAt (fun t => F (origin d,t)) 1 0 := by
    have hf' : HasDerivAt (fun t => c.f (ref d,t)) (slope d) 0 := by
      rw [← c.fd]; exact partial_last (n := 12) (by decide) c.fc
    have hg' : HasDerivAt (fun t => c.g (ref d,t)) 0 (c.f (ref d,0)) := by
      rw [c.f0, ← c.gd]; exact partial_last (n := 12) (by decide) c.gc
    simpa [F,origin,Function.comp_def] using!
      (hasDerivAt_id' (0:ℝ)).sub (hg'.comp (h := fun t => c.f (ref d,t)) 0 hf')
  obtain ⟨v,hv,hvc,hv',hu⟩ := implicit_finite (n := 12) (by decide) hc he hd one_ne_zero
  let x : State → ℝ := fun z => z.2.1 + c.f (z.1,v z)
  have hx : x (origin d) = -rad d := by unfold x; rw [hv]; simp [origin,c.f0]
  have hxc : ContDiffAt ℝ 12 x (origin d) := by
    have hcf : ContDiffAt ℝ 12 c.f ((origin d).1, v (origin d)) := by rw [hv]; exact c.fc
    exact (contDiffAt_fst.comp _ contDiffAt_snd).add
      (hcf.comp _ (f := fun z => (z.1,v z)) (contDiffAt_fst.prodMk hvc))
  refine ⟨⟨c,x,v,hx,hv,hxc,hvc,?_,?_⟩⟩
  · filter_upwards [hv'] with z hz
    change v z - c.g (z.1,x z) - z.2.2 = 0 at hz
    exact Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) (sub_eq_zero.mp hz))
  · have ht : Tendsto (fun z : State => (c.rect z,z.2.2)) (𝓝 (source d)) (𝓝 (origin d,0)) :=
      c.rectT.prodMk_nhds (continuousAt_snd.comp continuousAt_snd (x := source d))
    filter_upwards [ht.eventually hu] with z hz
    have he' : v (c.rect z) = z.2.2 := hz.mp (by
      simp [F, Curves.rect, Curves.U, Curves.W])
    exact ⟨by unfold x; rw [he']; simp [Curves.rect,Curves.U],he'⟩

namespace Chart
variable (c : Chart d)
def unrect (z : State) : State := (z.1,c.xx z,c.vv z)

@[simp] lemma unrect_origin : c.unrect (origin d) = source d := by
  rw [unrect,c.xx0,c.vv0]; rfl

lemma unrectC : ContDiffAt ℝ 12 c.unrect (origin d) :=
  contDiffAt_fst.prodMk (c.xxc.prodMk c.vvc)

lemma unrectT : Tendsto c.unrect (𝓝 (origin d)) (𝓝 (source d)) := by
  rw [← c.unrect_origin]
  exact c.unrectC.continuousAt

end Chart
end CrossZero.Saddle
