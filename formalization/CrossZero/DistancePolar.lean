module

public import CrossZero.DistanceMeridian

@[expose] public section

/-! Positive inverse radii and the intersection conditions for the
bottom edge and the two upper boundaries. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Real

def lineRadius (d : ℝ) (w : Plane) := d*w.2 + A d*|w.1|
def rootTerm (d : ℝ) (w : Plane) := √(A d ^ 2 * w.1^2 + d^2)
def arcRadius (d : ℝ) (w : Plane) := d*w.2 + rootTerm d w
def triRadius (d : ℝ) (w : Plane) := max (-w.2) (lineRadius d w)
def chainRadius (d : ℝ) (w : Plane) := max (-w.2) (arcRadius d w)

variable {w z : Plane} {u v d : ℝ}

lemma A_pos (hd : 0 < d) : 0 < A d := by unfold A; positivity

lemma tri_pos (hw : unit w) (hd : 0 < d) : 0 < triRadius d w := by
  rcases lt_trichotomy w.2 0 with hh|hh|hh
  · exact lt_max_of_lt_left (neg_pos.mpr hh)
  · have hn : w.1 ≠ 0 := by
      intro he
      unfold unit at hw
      rw [hh,he] at hw
      norm_num at hw
    exact lt_max_of_lt_right (by
      rw [lineRadius,hh,mul_zero,zero_add]
      exact mul_pos (A_pos hd) (abs_pos.mpr hn))
  exact lt_max_of_lt_right (add_pos_of_pos_of_nonneg (mul_pos hd hh)
    (mul_nonneg (A_pos hd).le (abs_nonneg _)))

lemma root_bounds (hd : 0 < d) (w : Plane) :
    A d * |w.1| ≤ rootTerm d w ∧ rootTerm d w ≤ A d * |w.1| + d := by
  have ha := A_pos hd
  have he : (A d*|w.1|)^2 = A d^2 * w.1^2 := by rw [mul_pow,sq_abs]
  rw [rootTerm,← he]
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [mul_nonneg (show 0 ≤ A d * |w.1| by positivity) hd.le]⟩

lemma tri_le (hd : 0 < d) (w : Plane) : triRadius d w ≤ chainRadius d w :=
  max_le_max le_rfl (add_le_add_right (root_bounds hd w).1 _)

lemma chain_pos (hw : unit w) (hd : 0 < d) : 0 < chainRadius d w :=
  (tri_pos hw hd).trans_le (tri_le hd w)

lemma max_formula {x y : ℝ} :
    (x ≤ u ∧ y ≤ u ∧ (u = x ∨ u = y)) ↔ u = max x y := by
  constructor
  · rintro ⟨hx,hy,he|he⟩
    · exact he.trans (max_eq_left (he ▸ hy)).symm
    exact he.trans (max_eq_right (he ▸ hx)).symm
  rintro rfl
  exact ⟨le_max_left _ _,le_max_right _ _,max_choice _ _⟩

lemma bottom_line (w : Plane) (hu : 0 < u) :
    (0 ≤ q (ray w u) ↔ -w.2 ≤ u) ∧ (q (ray w u) = 0 ↔ u = -w.2) := by
  simp only [q,ray]
  constructor <;> field_simp <;> constructor <;> intro <;> linarith

lemma tri_ray (w : Plane) (d : ℝ) (hu : 0 < u) :
    ray w u ∈ sides d ↔ u = triRadius d w := by
  have hh : edge d (ray w u) = lineRadius d w/u := by
    simp only [edge,ray,abs_div,abs_of_pos hu,lineRadius]
    ring
  rw [sides,mem_ofPred_eq,(bottom_line w hu).1,(bottom_line w hu).2,hh,
    div_le_one hu,div_eq_one_iff_eq hu.ne',eq_comm (a := lineRadius d w),max_formula]
  rfl

lemma sides_ne_zero (hz : z ∈ sides d) : z ≠ 0 := by
  rintro rfl
  simp [sides,edge,q] at hz

lemma plane_chain (hd : 0 < d) :
    poincareEmbed z ∈ chain d ↔
      0 ≤ q z ∧ z.2 ≤ chainY d z.1 ∧ (q z = 0 ∨ z.2 = chainY d z.1) := by
  constructor
  · rintro (⟨x,hx,he⟩|⟨x,hx,he⟩)
    · rw [← poincareEmbed_injective he]
      exact ⟨by norm_num [q],(chain_dom hd).mp hx,Or.inl (by norm_num [q])⟩
    rw [← poincareEmbed_injective he]
    have hh := (chain_dom hd).mp hx
    exact ⟨by change 0 ≤ 1+chainY d x; linarith,le_rfl,Or.inr rfl⟩
  rintro ⟨hh,hy,he⟩
  unfold q at hh
  have hz := (chain_dom hd).mpr (show -1 ≤ chainY d z.1 by linarith)
  rcases he with he|he
  · unfold q at he
    exact Or.inl ⟨z.1,hz,congrArg poincareEmbed (Prod.ext rfl (by dsimp; linarith))⟩
  exact Or.inr ⟨z.1,hz,congrArg poincareEmbed (Prod.ext rfl he.symm)⟩

end CrossZero.Distance
