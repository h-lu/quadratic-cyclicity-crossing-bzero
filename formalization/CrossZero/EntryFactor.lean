module

public import CrossZero.WeightNormalization

@[expose] public section

/-! A joint smooth extension of the exit amplitude. In the
physical range l = m y. This substitution removes the apparent
singularity in χ at m = 0. The exponent N is prescribed first. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal

abbrev Foot := Settings × ℝ

def atFoot (x : Foot) : BasePoint := (x.1,x.1.m*x.2,1/(1+x.2))

variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c v y a k ε : ℝ} {p : Settings}

lemma foot_eq (hm : 0 < p.m) (y : ℝ) : atFoot (p,y) = ray p (p.m*y) := by
  unfold atFoot ray
  rw [← mul_one_add,div_mul_eq_div_div,div_self hm.ne']

lemma foot_c {r : ℕ∞ω} {x : Foot} (hy : 1+x.2 ≠ 0) : ContDiffAt ℝ r atFoot x := by
  unfold atFoot Settings.m
  fun_prop (disch := exact hy)

namespace Weight
variable (w : Weight b N)

def coefficient (c : ℝ) (x : Foot) := w.B (c,atFoot x) / w.normValue c x.1

def factor (c : ℝ) (x : Foot) := (x.1.m*x.2)^N * w.coefficient c x

lemma coefficient_c (h : 0 < w.normValue c p) (hp : p.m+1 ≠ 0) (hy : 0 ≤ y) :
    ContDiffAt ℝ (n+2:ℕ) (w.coefficient c) (p,y) :=
  (w.smooth.contDiffAt.comp _ (f := fun x => (c,atFoot x))
    (contDiffAt_const.prodMk (foot_c (by dsimp;linarith)))).div
      ((w.norm_c c hp).comp (p,y) (f := Prod.fst) contDiffAt_fst) h.ne'

lemma factor_c (h : 0 < w.normValue c p) (hp : p.m+1 ≠ 0) (hy : 0 ≤ y) :
    ContDiffAt ℝ (n+2:ℕ) (w.factor c) (p,y) :=
  ((contDiffAt_fst.fst.fst.mul contDiffAt_snd).pow N).mul (w.coefficient_c h hp hy)

lemma factor_zero (hN : 0 < N) (hm : p.m = 0) (c y : ℝ) : w.factor c (p,y) = 0 := by
  simp [factor,hm,zero_pow hN.ne']

lemma factor_edge (hN : 0 < N) (p : Settings) (c : ℝ) : w.factor c (p,0) = 0 := by
  simp [factor,zero_pow hN.ne']

lemma factor_eq (hm : 0 < p.m) (c y : ℝ) :
    w.factor c (p,y) = w.product c p (p.m*y) / w.normValue c p := by
  simp only [factor,coefficient,foot_eq hm,product,restricted,mul_div_assoc]

namespace Valid
variable {w : Weight b N} (h : w.Valid c p ε)
include h

lemma open_factor (hy : p.m*y ∈ Ioc (0:ℝ) 1) (ha : allowed b c p (p.m*y) 1) :
    w.factor c (p,y) = Real.exp (-b.cost c p (p.m*y) 1) := by
  have hh := (w.comparison h.transport h.ready.ratio.le hy.1 hy.2 ha
    (fun t ht => h.box t (Icc_subset_Icc_left hy.1.le ht))).2 le_rfl
  rw [w.factor_eq h.ready.ratio,hh,balanced]
  exact mul_div_cancel_right₀ _ h.pos.ne'

lemma closed_factor (hy : p.m*y ∈ Ioc (0:ℝ) 1) (ha : ¬ allowed b c p (p.m*y) 1) :
    w.factor c (p,y) = 0 := by
  rw [w.factor_eq h.ready.ratio,w.stopped h.transport h.ready.toStrip h.box hy ha,zero_div]

lemma factor_pos_iff (hy : p.m*y ∈ Ioc (0:ℝ) 1) :
    0 < w.factor c (p,y) ↔ allowed b c p (p.m*y) 1 := by
  constructor
  · intro hf
    by_contra ha
    exact hf.ne' (h.closed_factor hy ha)
  · intro ha
    rw [h.open_factor hy ha]
    exact Real.exp_pos _

lemma reaches (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) ε) :
    Reaches (p.actual c).field (b.read c p (p.m*y) v) Bottom ↔ 0 < w.factor c (p,y) :=
  (h.ready.first hy hv).trans (h.factor_pos_iff ⟨hy.1,hy.2.le⟩).symm

end Valid
end Weight
end CrossZero.Horizontal
