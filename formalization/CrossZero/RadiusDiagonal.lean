module

public import CrossZero.RadiusSeparator

@[expose] public section

/-! Explicit normalization on the reflection-fixed plane, with room to
vary the principal parameters while holding the affine map fixed. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def hor (z : Z) := Real.sqrt (z.t/C z)
def ver (z : Z) := -L z/C z
def diag (z : Z) (p : Params) : QuadField :=
  ⟨ver z*(z.r/z.t)-1,p.b,C z/ver z-1,p.B,p.α,-p.k,
    p.δ,hor z-1,0,0,ver z-1,0⟩

def coeff (β : ℝ) (z : Z) : Params := (-β/z.t,-z.v*C z/(L z)^2,0,0,0)

def Good (z : Z) := 0 < z.t ∧ 0 < C z ∧ L z < 0

lemma C_cont : ContinuousAt C z₀ := by
  unfold C Z.p Z.l Z.v Z.r Z.t
  fun_prop (disch := simp [z₀])

lemma L_cont : ContinuousAt L z₀ := by
  unfold L Z.l Z.v Z.r Z.t
  fun_prop (disch := simp [z₀])

lemma good_near : ∀ᶠ z in 𝓝 z₀, Good z :=
  ((show ContinuousAt Z.t z₀ by unfold Z.t; fun_prop).eventually
    (lt_mem_nhds (by simp [Z.t,z₀]))).and
    ((C_cont.eventually (lt_mem_nhds (by simp))).and (L_cont.eventually (gt_mem_nhds (by simp))))

@[simp] lemma par_diag (z : Z) (p : Params) : par (diag z p) = p := by
  simp [par,diag,Params.B,Params.k,Params.b,Params.α,Params.δ]

@[simp] lemma a_diag (z : Z) (p : Params) : a (diag z p) = hor z := by simp [a,diag]
@[simp] lemma n_diag (z : Z) (p : Params) : n (diag z p) = ver z := by simp [n,diag]
@[simp] lemma s_diag (z : Z) (p : Params) : s (diag z p) = C z/ver z := by simp [s,diag]

@[simp] lemma hor_zero : hor z₀ = 1 := by simp [hor]; rfl
@[simp] lemma ver_zero : ver z₀ = 1 := by simp [ver]

@[simp] lemma diag_zero : diag z₀ 0 = 0 := by
  ext <;> simp [diag,Params.B,Params.k,Params.b,Params.α,Params.δ]
  norm_num [Z.r,Z.t,z₀]

@[simp] lemma coeff_zero : coeff 0 z₀ = 0 := by simp [coeff,Z.v,z₀]

set_option maxHeartbeats 700000 in
lemma diag_limit : Tendsto (fun x : Z × Params => diag x.1 x.2) (𝓝 (z₀,0)) (𝓝 0) := by
  have hc : ContinuousAt (fun x : Z × Params => C x.1) (z₀,0) :=
    C_cont.comp (f := Prod.fst) (x := (z₀, (0:Params))) continuousAt_fst
  have hl : ContinuousAt (fun x : Z × Params => L x.1) (z₀,0) :=
    L_cont.comp (f := Prod.fst) (x := (z₀, (0:Params))) continuousAt_fst
  have hv : ContinuousAt (fun x : Z × Params => ver x.1) (z₀,0) :=
    hl.neg.div hc (by simp)
  have ha : ContinuousAt (fun x : Z × Params => hor x.1) (z₀,0) :=
    ((show ContinuousAt (fun x : Z × Params => x.1.t) (z₀,0) by unfold Z.t; fun_prop).div
      hc (by simp)).sqrt
  have h : ContinuousAt (fun x : Z × Params => diag x.1 x.2) (z₀,0) := by
    apply QuadField.toFinCLE.toHomeomorph.isInducing.continuousAt_iff.mpr
    rw [continuousAt_pi]
    intro i
    change ContinuousAt (fun x : Z × Params => QuadField.toFin (diag x.1 x.2) i) (z₀,0)
    fin_cases i <;>
      simp [QuadField.toFin,diag,Params.b,Params.B,Params.α,Params.k,Params.δ,Z.r,Z.t] <;>
      fun_prop (disch := norm_num [z₀,ver,L,C,Z.l,Z.v,Z.t,Z.r,Z.p])
  simpa using h.tendsto

lemma coeff_limit : Tendsto (fun x : ℝ × Z => coeff x.1 x.2) (𝓝 (0,z₀)) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ × Z => C x.2) (0,z₀) :=
    C_cont.comp (f := Prod.snd) (x := ((0:ℝ), z₀)) continuousAt_snd
  have hl : ContinuousAt (fun x : ℝ × Z => L x.2) (0,z₀) :=
    L_cont.comp (f := Prod.snd) (x := ((0:ℝ), z₀)) continuousAt_snd
  have h : ContinuousAt (fun x : ℝ × Z => coeff x.1 x.2) (0,z₀) := by
    unfold coeff Z.t Z.v
    fun_prop (disch := first | solve | simp | norm_num [z₀])
  simpa using h.tendsto

lemma preimage_limit : Tendsto (fun x : ℝ × Z => diag x.2 (coeff x.1 x.2)) (𝓝 (0,z₀)) (𝓝 0) :=
  by
    have h : Tendsto (fun x : ℝ × Z => x.2) (𝓝 (0,z₀)) (𝓝 z₀) :=
      continuous_snd.tendsto ((0:ℝ),z₀)
    simpa only [Function.comp_def] using diag_limit.comp (h.prodMk_nhds coeff_limit)

end CrossZero.Radius
