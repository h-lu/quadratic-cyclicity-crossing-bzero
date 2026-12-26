module

public import CrossZero.DistanceAbscissa

@[expose] public section

/-! Undo both changes of coordinates at a moving point.  The final
reflection in the limit keeps the sign of the first coordinate fixed
without affecting either height. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius
def undo (X : QuadField) (z : Plane) :=
  (affine (Radius.chart X)).symm (turnSide (normal X) z)

lemma undo_mem {X : QuadField} {z : Plane} {S : Orbit} (h : z ∈ moved X S) :
    undo X z ∈ S := by
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := h
  rwa [undo,turn_twice,AffineEquiv.symm_apply_apply]

def restore (X : QuadField) (z : Plane) := turnSide (normal X) (undo X z)

def expand (u : QuadField) (t : ℝ) (w : Plane) : Plane :=
  (determinant u)⁻¹ • adj u (w - t • (u.q01,u.p00))

lemma expand_eq {u : QuadField} (hu : determinant u ≠ 0) (t : ℝ) (w : Plane) :
    t • (affine u).symm w = expand u t (t • w) := by
  have he : (affine u).symm w = (determinant u)⁻¹ • adj u (w-(u.q01,u.p00)) := by
    rw [affine,dite_eq_left hu]; rfl
  rw [he]
  ext <;> simp [expand,adj] <;> ring

variable {ι : Type*} {F : Filter ι} {Y : ι → QuadField} {t : ι → ℝ} {w : ι → Plane} {v : Plane}

lemma expand_limit (hY : Tendsto Y F (𝓝 (X_B 0))) (ht : Tendsto t F (𝓝 0))
    (hw : Tendsto w F (𝓝 v)) :
    Tendsto (fun i => expand (Radius.chart (Y i)) (t i) (w i)) F (𝓝 v) := by
  have hc : ContinuousAt (fun x : QuadField × ℝ × Plane => expand x.1 x.2.1 x.2.2)
      (0,0,v) := by
    unfold expand determinant adj a n
    fun_prop (disch := simp)
  have he : expand 0 0 v = v := by simp [expand,determinant,adj,a,n]
  simpa only [Function.comp_def,he] using hc.tendsto.comp
    ((chart_tendsto.comp hY).prodMk_nhds (ht.prodMk_nhds hw))

lemma restore_limit (hY : Tendsto Y F (𝓝 (X_B 0))) (ht : Tendsto t F (𝓝 0))
    (hw : Tendsto (fun i => t i • w i) F (𝓝 v)) :
    Tendsto (fun i => t i • restore (Y i) (w i)) F (𝓝 v) := by
  have hc : Continuous Params.reflect := by unfold Params.reflect; fun_prop
  have hp := (hc.tendsto _).comp (expand_limit hY ht ((hc.tendsto _).comp hw))
  have he : Params.reflect (Params.reflect v) = v := by simp [Params.reflect]
  rw [he] at hp
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [(expand_limit hY ht hw).eventually hS,hp.eventually hS,
    (chart_tendsto.comp hY).eventually Radius.regular] with i h₁ h₂ hr
  simp only [Function.comp_apply] at hr
  have hm (z : Plane) : t i • Params.reflect z = Params.reflect (t i • z) := by
    ext <;> simp [Params.reflect]
  change t i • restore (Y i) (w i) ∈ S
  rw [restore,undo]
  by_cases h : (normal (Y i)).α < 0
  · simp only [turnSide,ite_eq_left h,hm,expand_eq hr.1.ne']
    exact h₂
  simp only [turnSide,ite_eq_right h,expand_eq hr.1.ne']
  exact h₁

end CrossZero.Distance
