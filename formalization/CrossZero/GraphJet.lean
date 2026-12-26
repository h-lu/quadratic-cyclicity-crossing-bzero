module

public import CrossZero.GraphSection

@[expose] public section

/-! Bounds for the derivative equation of the moving graph. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

abbrev Pair (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] := Slope E F × Slope E F

def graphD (U : Slope E F) := (ContinuousLinearMap.id ℝ E).prod U

def update (A : E × F →L[ℝ] E) (B : E × F →L[ℝ] F) (c : ℝ) (Y : Pair E F) : Slope E F :=
  (B + c • (Y.2.comp A)).comp (graphD Y.1)

def Qgraph (Φ : E × F → E) (G : E × F → F) (c : ℝ) (u : E → F) (z : E × Pair E F) :=
  update (fderiv ℝ Φ (z.1,u z.1)) (fderiv ℝ G (z.1,u z.1)) c z.2

variable {A : E × F →L[ℝ] E} {B : E × F →L[ℝ] F} {a c : ℝ} {Y Z : Pair E F}

lemma graphD_le {L : ℝ} {U : Slope E F} (h : ‖U‖ ≤ L) (hL : 1 ≤ L) : ‖graphD U‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hL) (fun x => ?_)
  rw [Prod.norm_def]
  exact max_le (le_mul_of_one_le_left (norm_nonneg x) hL) (U.le_of_opNorm_le h x)

lemma graphD_sub (Y Z : Pair E F) : ‖graphD Y.1 - graphD Z.1‖ ≤ ‖Y-Z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  change ‖(x,Y.1 x)-(x,Z.1 x)‖ ≤ _
  rw [Prod.mk_sub_mk,sub_self]
  rw [Prod.norm_def]
  exact max_le (by dsimp; rw [norm_zero]; positivity) ((Y.1-Z.1).le_of_opNorm_le (norm_fst_le (Y-Z)) _)

lemma coef_bound (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ a) (hc : 0 ≤ c) (ha : c ≤ a)
    {U : Slope E F} (hu : ‖U‖ ≤ 1) : ‖B+c • U.comp A‖ ≤ 3*a := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hc]
  refine (add_le_add hB (mul_le_mul ha (show ‖U.comp A‖ ≤ 2 from ?_) (norm_nonneg _) (hc.trans ha))).trans ?_
  · exact (U.opNorm_comp_le A).trans ((mul_le_mul hu hA (norm_nonneg _) zero_le_one).trans_eq
      (by norm_num : (1:ℝ)*2=2))
  linarith

lemma update_le (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ a) (hc : 0 ≤ c) (ha : c ≤ a)
    (hY : ‖Y‖ ≤ 1) : ‖update A B c Y‖ ≤ 3*a := by
  have hn := coef_bound hA hB hc ha ((norm_snd_le Y).trans hY)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (graphD_le ((norm_fst_le Y).trans hY) le_rfl)).trans hn)

lemma update_lip (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ a) (hc : 0 ≤ c) (ha : c ≤ a)
    (hY : ‖Y‖ ≤ 3/2) (hZ : ‖Z‖ ≤ 1) :
    ‖update A B c Y - update A B c Z‖ ≤ 6*a*‖Y-Z‖ := by
  have hp := hc.trans ha
  let U := B + c • Z.2.comp A
  have hu : ‖U‖ ≤ 3*a := coef_bound hA hB hc ha ((norm_snd_le Z).trans hZ)
  have h1 : ‖U.comp (graphD Y.1-graphD Z.1)‖ ≤ 3*a*‖Y-Z‖ :=
    (U.opNorm_comp_le _).trans (mul_le_mul hu (graphD_sub _ _) (norm_nonneg _) (by positivity))
  have h2 : ‖(c • ((Y.2-Z.2).comp A)).comp (graphD Y.1)‖ ≤ 3*a*‖Y-Z‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hc]
    have hg := graphD_le ((norm_fst_le Y).trans hY) (by norm_num)
    have hb := (ContinuousLinearMap.opNorm_comp_le (Y.2-Z.2) A).trans
      (mul_le_mul (norm_snd_le (Y-Z)) hA (norm_nonneg _) (norm_nonneg _))
    exact (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hp) hg (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have he : update A B c Y - update A B c Z =
      U.comp (graphD Y.1-graphD Z.1) + (c • ((Y.2-Z.2).comp A)).comp (graphD Y.1) := by
    ext v
    simp only [U,update,ContinuousLinearMap.comp_apply,add_apply,sub_apply,smul_apply,
      map_sub,smul_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end CrossZero.Fiber
