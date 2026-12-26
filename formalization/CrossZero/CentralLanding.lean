module

public import CrossZero.HorizontalHit

@[expose] public section

/-! Compact final flight from a fixed negative abscissa. -/
noncomputable section
open Set Filter Topology Metric Real
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber Saddle

variable {a : ℝ}

lemma central_base (ha : a < 0) : Clear (0:Params).field (a,-1) ∧
    (bottomHit ((0:Params).field,(a,-1))).2 = (0,-1) := by
  let f (t : ℝ) : Plane := (a+t,-1)
  have ht := neg_pos.mpr ha
  have hd : Segment (0:Params).field f (-a) := by
    intro t _
    refine (((hasDerivAt_id' t).const_add a).prodMk (hasDerivAt_const _ _)).congr_deriv ?_
    rw [Params.field,Y_eval]
    simp [Params.B,Params.k,Params.α,Params.b,Params.δ,f,q]
  have h0 : f 0 = (a,-1) := by simp [f]
  have he : f (-a) = (0,-1) := by simp [f]
  have hb : Bottom (f (-a)) := by rw [he]; constructor <;> norm_num [q]
  have hn (s) (hs : s ∈ Ico 0 (-a)) : ¬ ClosedBottom (f s) :=
    fun h => (show a+s < 0 by linarith [hs.2]).ne h.1
  have hh : FirstHit (0:Params).field (a,-1) Bottom (-a) (f (-a)) :=
    ⟨ht,hb,f,hd,h0,rfl,fun s hs h => hn s ⟨hs.1.le,hs.2⟩ ⟨h.1,h.2.le⟩⟩
  exact ⟨⟨-a,ht,f,hd,h0,hb,hn⟩,by simp only [bottomHit,hh.eq_hit,he]⟩

lemma central_regular (ha : a < 0) :
    ContDiffAt ℝ (⊤:ℕ∞) landed (((0:Params),a),0) ∧
    (landed (((0:Params),a),0)).2 = (0,-1) ∧
    ∀ᶠ z in 𝓝 (((0:Params),a),(0:ℝ)), Clear (ini z).1 (ini z).2 := by
  obtain ⟨hc,he⟩ := central_base ha
  have hv : (((0:Params)).field.eval (bottomHit (((0:Params)).field,(a,-1))).2).1 ≠ 0 := by
    rw [he, Params.field,Y_eval]; simp [q]
  obtain ⟨hs,ho⟩ := hc.smooth hv
  have ei : ini (((0:Params),a),0) = (((0:Params)).field,(a,-1)) := by simp [ini]
  rw [← ei] at hs ho he
  exact ⟨hs.comp _ (f := ini) iniC.contDiffAt,he,iniC.continuous.continuousAt.eventually ho⟩

lemma central_pos (ha : a < 0) :
    0 < lastD L (((0:Params),a),0) := by
  obtain ⟨hc,he,ho⟩ := central_regular ha
  let v := fun t : ℝ => (((0:Params),a),t)
  let τ := fun t => (landed (v t)).1
  let x := fun t : ℝ => (a,t-1)
  let y := fun t => (landed (v t)).2
  have hv : DifferentiableAt ℝ v 0 := by unfold v; fun_prop
  have ht : DifferentiableAt ℝ τ 0 :=
    (hc.fst.differentiableAt (by simp)).comp _ (f := v) hv
  have hy : DifferentiableAt ℝ y 0 :=
    (hc.snd.differentiableAt (by simp)).comp _ (f := v) hv
  have hx : HasDerivAt x ((0,1):Plane) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).sub_const _)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), FirstHit ((0:Params)).field (x t) Bottom (τ t) (y t) :=
    (hv.continuousAt.eventually ho).mono fun _ h' => h'.reaches.spec
  obtain ⟨γ,_,_,_,_,hd⟩ := FirstHit.det hh hx hy.hasDerivAt ht.hasDerivAt
  have hdy : lastD L (((0:Params),a),0) = (deriv y 0).2 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      hy.hasDerivAt).const_add 1).deriv
  have he' : y 0 = (0,-1) := he
  rw [he',det2_apply,det2_apply,Params.field,Y_eval,Y_eval] at hd
  simp [x,q,Params.B,Params.k,Params.α,Params.b,Params.δ] at hd
  rw [hdy,hd]
  exact exp_pos _

def heightFactor (z : Mark) := divide L z
def flat (p : Params) (a : ℝ) := L ((p,a),0)

lemma central_split (z : Mark) :
    L z = flat z.1.1 z.1.2 + z.2*heightFactor z := by
  rw [heightFactor,divide_mul]
  unfold flat
  abel

lemma central_factor_c (ha : a < 0) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) heightFactor (((0:Params),a),0) := by
  apply divide_smooth_zero
  exact contDiffAt_const.add (((central_regular ha).1.of_le (by simp)).snd.snd)

lemma central_factor_pos (ha : a < 0) : 0 < heightFactor (((0:Params),a),0) :=
  by simpa [heightFactor,divide] using central_pos ha

end CrossZero.Horizontal
