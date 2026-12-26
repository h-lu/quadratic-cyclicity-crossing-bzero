module

public import CrossZero.LawDerivative

@[expose] public section

/-! Strict differentiability controls divided differences between two
reflected parameters at a common section height. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

variable {ι : Type} {L : Filter ι}

lemma diff_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v : ι → E} {r : ι → ℝ} {x₀ v₀ : E} {f : E → ℝ} {D : E →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt f D x₀)
    (hx : Tendsto x L (𝓝 x₀)) (hy : Tendsto y L (𝓝 x₀))
    (hv : Tendsto v L (𝓝 v₀)) (hr : ∀ i, r i ≠ 0) (he : ∀ i, x i - y i = r i • v i) :
    Tendsto (fun i => (f (x i)-f (y i)) / r i) L (𝓝 (D v₀)) := by
  have hb : (fun i => x i - y i) =O[L] r := by
    refine isBigO_iff'.mpr ⟨‖v₀‖+1,by positivity,?_⟩
    filter_upwards [hv.norm.eventually (gt_mem_nhds (lt_add_one ‖v₀‖))] with i hi
    rw [he,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)
  have ho := (hd.isLittleO.comp_tendsto (hx.prodMk_nhds hy)).trans_isBigO hb
  have hl := ho.tendsto_div_nhds_zero.add (D.continuous.continuousAt.tendsto.comp hv)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards with i
  change (f (x i)-f (y i)-D (x i-y i)) / r i + D (v i) = _
  rw [he,map_smul,smul_eq_mul]
  have hn := hr i
  field_simp
  ring

abbrev Axis := ℝ × ℝ × ℝ

def asym (p : Params) : Axis := (p.α,p.b,p.δ)
def size (p : Params) := ‖asym p‖
def dir (p : Params) : Axis := (size p)⁻¹ • asym p
def vel (w : Axis) : Params := (0,0,w)

lemma size_pos {p : Params} (h : asym p ≠ 0) : 0 < size p := norm_pos_iff.mpr h
lemma dir_norm {p : Params} (h : asym p ≠ 0) : ‖dir p‖ = 1 := by
  rw [dir,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (size_pos h).le)]
  exact inv_mul_cancel₀ (size_pos h).ne'
lemma size_dir {p : Params} (h : asym p ≠ 0) : size p • dir p = asym p :=
  smul_inv_smul₀ (size_pos h).ne' _
lemma b_dir {p : Params} (h : asym p ≠ 0) : p.b = size p * (dir p).2.1 :=
  congrArg (fun w : Axis => w.2.1) (size_dir h).symm

lemma diff_rev {p : Params} (h : asym p ≠ 0) :
    p - rev p = size p • ((2:ℝ) • vel (dir p)) := by
  rw [smul_comm]
  have he : size p • vel (dir p) = vel (asym p) := by
    simp only [vel,Prod.smul_mk,smul_zero,size_dir h]
  rw [he]
  ext <;> simp [rev,asym,vel,Params.α,Params.b,Params.δ,Params.B,Params.k] <;> ring

@[fun_prop] lemma vel_cont : Continuous vel := by unfold vel; fun_prop

variable {d : ℝ} {p : ι → Params} {w : Axis} {n : ℕ∞ω}
def variation (F : Params → ℝ) (d : ℝ) (w : Axis) := fderiv ℝ F (ref d) (vel w)
def variation₂ (F : Params × ℝ → ℝ) (d : ℝ) (w : Axis) :=
  fderiv ℝ F (tip d) (vel w,0)

lemma diff_lim {F : Params → ℝ} (hc : ContDiffAt ℝ n F (ref d)) (hn : n ≠ 0)
    (hp : Tendsto p L (𝓝 (ref d))) (hw : Tendsto (fun i => dir (p i)) L (𝓝 w))
    (ha : ∀ i, asym (p i) ≠ 0) :
    Tendsto (fun i => (F (p i)-F (rev (p i))) / size (p i)) L (𝓝 (2 * variation F d w)) := by
  have hv := vel_cont.continuousAt.tendsto.comp hw
  have h := diff_limit (hd := hc.hasStrictFDerivAt (hc.differentiableAt hn).hasFDerivAt hn)
    hp ((rev_tends d).comp hp) (tendsto_const_nhds (x := (2:ℝ)) |>.smul hv)
    (fun i => (size_pos (ha i)).ne') (fun i => diff_rev (ha i))
  rw [map_smul,smul_eq_mul] at h
  exact h

lemma diff_lim₂ {Q : ι → ℝ} {F : Params × ℝ → ℝ} (hc : ContDiffAt ℝ n F (tip d)) (hn : n ≠ 0)
    (hp : Tendsto p L (𝓝 (ref d))) (hQ : Tendsto Q L (𝓝 (top d)))
    (hw : Tendsto (fun i => dir (p i)) L (𝓝 w)) (ha : ∀ i, asym (p i) ≠ 0) :
    Tendsto (fun i => (F (p i,Q i)-F (rev (p i),Q i)) / size (p i)) L
      (𝓝 (2 * variation₂ F d w)) := by
  have hv := (vel_cont.continuousAt.tendsto.comp hw).prodMk_nhds
    (tendsto_const_nhds (x := (0:ℝ)))
  have he (i : ι) : (p i,Q i) - (rev (p i),Q i) = size (p i) • ((2:ℝ) • (vel (dir (p i)),(0:ℝ))) :=
    Prod.ext (diff_rev (ha i)) (by simp)
  have h := diff_limit (hd := hc.hasStrictFDerivAt (hc.differentiableAt hn).hasFDerivAt hn)
    (hp.prodMk_nhds hQ) (((rev_tends d).comp hp).prodMk_nhds hQ)
    (tendsto_const_nhds (x := (2:ℝ)) |>.smul hv)
    (fun i => (size_pos (ha i)).ne') he
  rw [map_smul,smul_eq_mul] at h
  exact h

end CrossZero.Saddle
