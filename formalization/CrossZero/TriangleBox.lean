module

public import CrossZero.TriangleWindow

@[expose] public section

/-! The closed triangle and its boundary in the coordinates of the
power-law reference family. The ambient box includes the bottom edge. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

def slopeLine (U r : ℝ) := √(U-2) * (1-r/U)
def box (U : ℝ) := Icc (-√(U-2)) (√(U-2)) ×ˢ Icc (-1:ℝ) (U-1)
def outline (U : ℝ) : Orbit :=
  {z ∈ box U | q z = 0 ∨ |z.1| = slopeLine U (q z)}
def picture (U : ℝ) := poincareEmbed '' outline U

variable {U : ℝ} {z : Plane}

lemma box_iff : z ∈ box U ↔ |z.1| ≤ √(U-2) ∧ 0 ≤ q z ∧ q z ≤ U := by
  change (-√(U-2) ≤ z.1 ∧ z.1 ≤ √(U-2)) ∧ -1 ≤ z.2 ∧ z.2 ≤ U-1 ↔ _
  rw [abs_le]
  unfold q
  constructor <;> rintro ⟨ha,hb,hc⟩ <;> exact ⟨ha,by linarith,by linarith⟩

lemma compact_box (U : ℝ) : IsCompact (box U) := isCompact_Icc.prod isCompact_Icc
lemma convex_box (U : ℝ) : Convex ℝ (box U) := (convex_Icc _ _).prod (convex_Icc _ _)

lemma compact_outline (U : ℝ) : IsCompact (outline U) := by
  have he : Continuous (fun z => slopeLine U (q z)) := by unfold slopeLine; fun_prop
  exact (compact_box U).inter_right ((isClosed_eq continuous_q continuous_const).union
    (isClosed_eq continuous_fst.abs he))

lemma outline_nonempty (h : 2 < U) : (outline U).Nonempty :=
  ⟨(0,-1),box_iff.mpr (by simp [q]; linarith),Or.inl (by norm_num [q])⟩

lemma in_outline (hz : z ∈ outline U) : |z.1| ≤ slopeLine U (q z) := by
  rcases hz.2 with he|he
  · rw [he,slopeLine,zero_div,sub_zero,mul_one]
    exact (box_iff.mp hz.1).1
  exact he.le

lemma approach {t : ℝ} (hu : 2 < U) (hz : z ∈ outline U) (ht : t ∈ Ioo (0:ℝ) 1) :
    t • z ∈ box U ∧ 0 < q (t • z) ∧ |(t • z).1| < slopeLine U (q (t • z)) := by
  have hp : 0 < U := by linarith
  have hs := sqrt_pos.mpr (sub_pos.mpr hu)
  have hh : 0 < slopeLine U 1 := mul_pos hs (sub_pos.mpr
    ((div_lt_one hp).mpr (by linarith)))
  have he : slopeLine U (q (t • z)) =
      t*slopeLine U (q z) + (1-t)*slopeLine U 1 := by
    simp only [slopeLine,q,Prod.smul_snd,smul_eq_mul]
    ring
  obtain ⟨_,hq,_⟩ := box_iff.mp hz.1
  have hk : (0:Plane) ∈ box U := box_iff.mpr (by simp [q]; linarith)
  have hx := convex_box U hz.1 hk ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
  refine ⟨by simpa using hx,?_,?_⟩
  · simp only [q,Prod.smul_snd,smul_eq_mul]
    unfold q at hq
    nlinarith [ht.1,ht.2]
  rw [he,Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos ht.1]
  exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left (in_outline hz) ht.1.le)
    (mul_pos (sub_pos.mpr ht.2) hh)

end CrossZero.Power.Upper.Triangle
