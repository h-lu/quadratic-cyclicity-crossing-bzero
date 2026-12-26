module

public import CrossZero.SkewLipschitz

@[expose] public section

/-! The linearized section equation again contracts. Its inhomogeneous
term is independent of the unknown derivative. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

abbrev Slope (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] := E →L[ℝ] F

def jet (A : E →L[ℝ] E) (B : E × F × F →L[ℝ] F) (Y : Slope E F × Slope E F) : Slope E F :=
  B.comp ((ContinuousLinearMap.id ℝ E).prod (Y.1.prod (Y.2.comp A)))

lemma jet_apply (A : E →L[ℝ] E) (B : E × F × F →L[ℝ] F) (Y : Slope E F × Slope E F) (v : E) :
    jet A B Y v = B (v,Y.1 v,Y.2 (A v)) := rfl

lemma jet_zero (A : E →L[ℝ] E) (B : E × F × F →L[ℝ] F) : ‖jet A B 0‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [jet_apply]
  exact (B.le_opNorm _).trans (by simp [Prod.norm_def])

lemma jet_lip {A : E →L[ℝ] E} {B : E × F × F →L[ℝ] F} {ρ : ℝ} (hA : ‖A‖ ≤ 2)
    (hρ : 0 ≤ ρ) (hB : ∀ y, ‖B (0,y)‖ ≤ ρ*‖y‖) : Lip (2*ρ) (jet A B) := by
  intro Y Z
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [sub_apply,jet_apply,jet_apply,← map_sub,Prod.mk_sub_mk,sub_self]
  refine (hB _).trans ?_
  rw [show 2*ρ*‖Y-Z‖*‖v‖ = ρ*(‖Y-Z‖*(2*‖v‖)) by ring]
  apply mul_le_mul_of_nonneg_left _ hρ
  refine pair_le ?_ ?_
  · exact ((Y.1-Z.1).le_of_opNorm_le (norm_fst_le (Y-Z)) v).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) (norm_nonneg _))
  exact ((Y.2-Z.2).le_of_opNorm_le (norm_snd_le (Y-Z)) (A v)).trans
    (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA _) (norm_nonneg _))

def jetMap (A : E →L[ℝ] E) (B : E × F × F →L[ℝ] F) :
    (Slope E F × Slope E F) →L[ℝ] Slope E F :=
  { toFun := fun Y => B.comp ((0 : E →L[ℝ] E).prod (Y.1.prod (Y.2.comp A)))
    map_add' := by
      intro Y Z
      ext v
      change B (0,(Y.1+Z.1) v,(Y.2+Z.2) (A v)) =
        B (0,Y.1 v,Y.2 (A v)) + B (0,Z.1 v,Z.2 (A v))
      rw [← map_add]
      simp
    map_smul' := by
      intro c Y
      change B.comp ((0 : E →L[ℝ] E).prod ((c • Y.1).prod ((c • Y.2).comp A))) =
        c • B.comp ((0 : E →L[ℝ] E).prod (Y.1.prod (Y.2.comp A)))
      ext v
      change B (0,c • Y.1 v,c • Y.2 (A v)) = c • B (0,Y.1 v,Y.2 (A v))
      rw [← map_smul B]
      exact congrArg B (Prod.ext (smul_zero c).symm rfl)
    cont := by
      exact (contDiff_const (n := 1) (c := B) (𝕜 := ℝ) |>.clm_comp
        (clm_pair contDiff_const (clm_pair contDiff_fst (contDiff_snd.clm_comp contDiff_const)))).continuous }

lemma jet_affine (A : E →L[ℝ] E) (B : E × F × F →L[ℝ] F) (Y : Slope E F × Slope E F) :
    jet A B Y = jet A B 0 + jetMap A B Y := by
  ext v
  change B (v,Y.1 v,Y.2 (A v)) = B (v,0,0) + B (0,Y.1 v,Y.2 (A v))
  rw [← map_add]
  simp

def stepJet (f : E → E) (Q : E × F × F → F) (u : E → F)
    (z : E × Slope E F × Slope E F) : Slope E F :=
  jet (fderiv ℝ f z.1) (fderiv ℝ Q (z.1,u z.1,u (f z.1))) z.2

variable {n : ℕ} {ρ R : ℝ} {f : E → E} {Q : E × F × F → F} {u : E → F}

lemma stepJet_smooth (hf : ContDiff ℝ (n+1 : ℕ) f) (hQ : ContDiff ℝ (n+1 : ℕ) Q)
    (hu : ContDiff ℝ n u) : ContDiff ℝ n (stepJet f Q u) := by
  have h1 : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 : ContDiff ℝ n (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have h3 := hf.of_le (show (n:ℕ∞ω) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ n)
  have h4 := h2.comp (contDiff_id.prodMk (hu.prodMk (hu.comp h3)))
  exact (h4.comp contDiff_fst).clm_comp (clm_pair contDiff_const
    (clm_pair contDiff_snd.fst (contDiff_snd.snd.clm_comp (h1.comp contDiff_fst))))

lemma stepJet_param (x : E) (y : Slope E F × Slope E F) :
    HasFDerivAt (fun z => stepJet f Q u (x,z))
      (jetMap (fderiv ℝ f x) (fderiv ℝ Q (x,u x,u (f x)))) y := by
  apply (ContinuousLinearMap.hasFDerivAt _).const_add (stepJet f Q u (x,0)) |>.congr_of_eventuallyEq
  exact Eventually.of_forall (fun z => jet_affine _ _ z)

lemma stepJet_outside (s : Skew f Q (n+1) ρ R) :
    ∃ M : ℝ, ∃ A : E →L[ℝ] E, ∃ B : E × Slope E F × Slope E F →L[ℝ] Slope E F,
      ∀ x, M < ‖x‖ → fderiv ℝ f x = A ∧ ∀ y, fderiv ℝ (stepJet f Q u) (x,y) = B := by
  obtain ⟨M,A,B,h⟩ := s.outside
  let U := (jetMap A B).comp (ContinuousLinearMap.snd ℝ E _)
  refine ⟨M,A,U,fun x hx => ⟨(h x hx).1,fun y => ?_⟩⟩
  apply HasFDerivAt.fderiv
  apply (U.hasFDerivAt.const_add (jet A B 0)).congr_of_eventuallyEq
  have ht : ContinuousAt (fun z : E × Slope E F × Slope E F => ‖z.1‖) (x,y) := by fun_prop
  filter_upwards [ht.eventually (lt_mem_nhds hx)] with z hz
  rw [stepJet,(h z.1 hz).1,(h z.1 hz).2,jet_affine]
  rfl

lemma Skew.jet_lip' (s : Skew f Q (n+1) ρ R) (hb : ∀ x, ‖u x‖ ≤ R) (x : E) :
    Lip (2*ρ) (fun z => stepJet f Q u (x,z)) :=
  jet_lip (A := fderiv ℝ f x) (B := fderiv ℝ Q (x,u x,u (f x)))
    (s.bounded x) s.nonneg (s.shrink x _ (pair_le (hb x) (hb (f x))))

lemma Skew.next (s : Skew f Q (n+1) ρ R) (hb : ∀ x, ‖u x‖ ≤ R) (hu : ContDiff ℝ n u)
    (S : ℝ) : Skew f (stepJet f Q u) n (2*ρ) S := by
  have hQ := stepJet_smooth s.base s.smooth hu
  refine ⟨s.lower.base,hQ,s.bounded,?_,mul_nonneg (by norm_num) s.nonneg,?_,stepJet_outside s⟩
  · intro x y _ w
    by_cases hd : DifferentiableAt ℝ (stepJet f Q u) (x,y)
    · have h := (hd.hasFDerivAt.comp (f := fun z => (x,z)) y
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).unique (stepJet_param x y)
      have he : fderiv ℝ (stepJet f Q u) (x,y) (0,w) =
          jetMap (fderiv ℝ f x) (fderiv ℝ Q (x,u x,u (f x))) w := DFunLike.congr_fun h w
      rw [he,← add_sub_cancel_left (jet (fderiv ℝ f x) (fderiv ℝ Q (x,u x,u (f x))) 0)
        (jetMap (fderiv ℝ f x) (fderiv ℝ Q (x,u x,u (f x))) w),← jet_affine]
      simpa only [sub_zero] using! s.jet_lip' hb x w 0
    rw [fderiv_zero_of_not_differentiableAt hd]
    simp only [zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) s.nonneg) (norm_nonneg _)
  · rw [show 2*ρ*2^n = ρ*2^(n+1) by ring]
    exact s.gap

end CrossZero.Fiber
