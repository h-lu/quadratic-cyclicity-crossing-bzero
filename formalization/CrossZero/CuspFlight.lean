module

public import CrossZero.TheoremFour
public import FourCycles.FlowAlong

@[expose] public section

/-! Analyticity of the actual first passage, with joint dependence on all coefficients
and the upper height. The local analytic flight is compared at the moving first hit. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Scalar implicit time, including uniqueness on a product neighborhood. -/
theorem analytic_time {F : E × ℝ → ℝ} {x : E} {T v : ℝ}
    (hc : ContDiffAt ℝ ω F (x,T)) (he : F (x,T) = 0)
    (hd : HasDerivAt (fun t => F (x,t)) v T) (hv : v ≠ 0) :
    ∃ τ : E → ℝ, τ x = T ∧ ContDiffAt ℝ ω τ x ∧
      (∀ᶠ p in 𝓝 x, F (p,τ p) = 0) ∧
      (∀ᶠ z in 𝓝 (x,T), F z = 0 ↔ τ z.1 = z.2) := by
  have hin : HasFDerivAt (fun t : ℝ => (x,t)) (ContinuousLinearMap.inr ℝ E ℝ) T :=
    ((hasFDerivAt_const x T).prodMk (hasFDerivAt_id T)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have hi : (fderiv ℝ F (x,T) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    exact (((hc.differentiableAt (by simp)).hasFDerivAt.comp T hin).hasDerivAt.unique hd).trans_ne hv
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · simpa only [he] using hc.eventually_apply_implicitFunction hn hi
  · simpa only [he] using hc.eventually_apply_eq_iff_implicitFunction hn hi

end

open FourCycles.Flow

def start (σ : ℝ) (v : Params × ℝ) : Data :=
  (coefficients (asField (σ • v.1.field)), upperTurn v.1.δ v.2)

lemma start_analytic (σ : ℝ) {p : Params} {Q : ℝ} (hQ : Q ≠ 0) :
    ContDiffAt ℝ ω (start σ) (p,Q) := by
  have ha : ContDiff ℝ ω (fun p : Params => coefficients (asField (σ • p.field))) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [coefficients,asField,Params.field,Y,chartField,Params.B,
      Params.k,Params.α,Params.b,Params.δ] <;> fun_prop
  refine (ha.contDiffAt.comp _ contDiffAt_fst).prodMk ?_
  unfold upperTurn Params.δ
  fun_prop (disch := exact hQ)

private lemma agree {p : Params} {σ Q : ℝ} (h : p.transShot σ Q)
    {f : ℝ → Plane} (hz : f 0 = upperTurn p.δ Q)
    (hs : Segment (σ • p.field) f (p.shot σ Q).1) :
    f (p.shot σ Q).1 = (p.shot σ Q).2 := by
  obtain ⟨ht,_,γ,hγ,h₀,he,_⟩ := h.hits
  exact (hs.unique hγ (hz.trans h₀.symm)
    (right_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)).trans (he.trans h.endpoint.symm)

private lemma pull {σ : ℝ} (v : Params × ℝ) (f : Data × ℝ → Plane) {t : ℝ}
    (hd : HasDerivAt (fun s => f (start σ v,s))
      ((field (start σ v).1).eval (f (start σ v,t))) t) :
    HasDerivAt (fun s => f (start σ v,s)) ((σ • v.1.field).eval (f (start σ v,t))) t := by
  have he : field (start σ v).1 = asField (σ • v.1.field) := rfl
  rw [he,asField_eval] at hd
  exact hd

private lemma analytic_graph {p : Params} {σ Q : ℝ} (h : p.transShot σ Q) :
    let x := (p,Q)
    let τ : Params × ℝ → ℝ := fun v => (v.1.shot σ v.2).1
    ∃ g : (Params × ℝ) × ℝ → Plane, ContDiffAt ℝ ω g (x,τ x) ∧
      HasDerivAt (fun t => (g (x,t)).1) (((σ • p.field).eval (p.shot σ Q).2).1) (τ x) ∧
      ∀ᶠ v in 𝓝 x, g (v,τ v) = (v.1.shot σ v.2).2 := by
  let x := (p,Q)
  let τ : Params × ℝ → ℝ := fun v => (v.1.shot σ v.2).1
  have ht : ContinuousAt τ x := h.smooth.1.fst.continuousAt
  obtain ⟨hT,_,γ,hγ,h₀,_,_⟩ := h.hits
  obtain ⟨f,U,hU,δ,hδ,_,hf⟩ := analytic_along (coefficients (asField (σ • p.field))) hT.le
    (z := γ) (by rw [field_coefficients,asField_eval]; exact hγ)
  rw [h₀] at hU
  have hs := start_analytic (p := p) σ h.1
  have hu : ∀ᶠ v in 𝓝 x, start σ v ∈ U := hs.continuousAt.eventually hU
  let g : (Params × ℝ) × ℝ → Plane := fun z => f (start σ z.1,z.2)
  have he : ∀ᶠ v in 𝓝 x, g (v,τ v) = (v.1.shot σ v.2).2 := by
    filter_upwards [hu,ht.eventually (gt_mem_nhds (lt_add_of_pos_right (τ x) hδ)),
      h.smooth.2] with v hv ht' hv'
    have hvf := hf _ hv
    have hvγ : Segment (σ • v.1.field) (fun t => g (v,t)) (τ v) := by
      intro t htt
      have hft := (hvf.2 t ⟨neg_lt_zero.mpr hδ |>.trans_le htt.1,htt.2.trans_lt ht'⟩).2
      exact pull v f hft
    exact agree (f := fun t => g (v,t)) hv' hvf.1 hvγ
  obtain ⟨ha,hd⟩ := (hf _ hu.self_of_nhds).2 (τ x)
    ⟨(neg_lt_zero.mpr hδ).trans hT,lt_add_of_pos_right _ hδ⟩
  have hu' : ContDiffAt ℝ ω (fun z : (Params × ℝ) × ℝ => (start σ z.1,z.2)) (x,τ x) :=
    (hs.comp (f := Prod.fst) (x,τ x) contDiffAt_fst).prodMk contDiffAt_snd
  have hg : ContDiffAt ℝ ω g (x,τ x) := by
    have hfa : ContDiffAt ℝ ω f (start σ x,τ x) := ha.contDiffAt
    exact ContDiffAt.comp (g := f) (f := fun z : (Params × ℝ) × ℝ => (start σ z.1,z.2))
      (x,τ x) hfa hu'
  have hv : HasDerivAt (fun t => (g (x,t)).1)
      (((σ • p.field).eval (p.shot σ Q).2).1) (τ x) := by
    rw [← show g (x,τ x) = (p.shot σ Q).2 from he.self_of_nhds]
    exact (pull x f hd).fst
  exact ⟨g,hg,hv,he⟩

lemma shot_analytic {p : Params} {σ Q : ℝ} (h : p.transShot σ Q) :
    ContDiffAt ℝ ω (fun v : Params × ℝ => v.1.shot σ v.2) (p,Q) := by
  let x := (p,Q)
  let τ : Params × ℝ → ℝ := fun v => (v.1.shot σ v.2).1
  have ht : ContinuousAt τ x := h.smooth.1.fst.continuousAt
  obtain ⟨g,hg,hv,he⟩ := analytic_graph h
  have hn : ((σ • p.field).eval (p.shot σ Q).2).1 ≠ 0 := by
    rw [QuadField.eval_smul,Prod.smul_fst,smul_eq_mul]
    exact mul_ne_zero h.2.1 h.2.2.2.ne'
  have hzero : ∀ᶠ v in 𝓝 x, (g (v,τ v)).1 = 0 := by
    filter_upwards [he,h.smooth.2] with v he' hv'
    rw [he',hv'.endpoint]
  obtain ⟨ψ,_,hψ,_,hi⟩ := analytic_time hg.fst hzero.self_of_nhds hv hn
  have hτ : ContDiffAt ℝ ω τ x := by
    apply hψ.congr_of_eventuallyEq
    filter_upwards [hzero,(continuousAt_id.prodMk ht).eventually hi] with v hz hv'
    exact (hv'.mp hz).symm
  have hgg : ContDiffAt ℝ ω (fun v => g (v,τ v)) x :=
    hg.comp (f := fun v => (v,τ v)) x (contDiffAt_id.prodMk hτ)
  have hz : ContDiffAt ℝ ω (fun v : Params × ℝ => (v.1.shot σ v.2).2) x :=
    hgg.congr_of_eventuallyEq (he.mono fun _ h' => h'.symm)
  exact hτ.prodMk hz

end CrossZero.Cusp
