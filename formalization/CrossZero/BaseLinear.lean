module

public import CrossZero.BaseMoments

@[expose] public section

/-! A single change of sign carried by b and δ even when α = 0. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Melnikov.Base
variable {Q S D : ℝ}

def line (D a : ℝ) : Params := (0,0,0,a,a*D)
def direction (D : ℝ) : Params := (0,0,0,1,D)

def velocity (p : Params) (D Q : ℝ) :=
  fderiv ℝ (fun z : Params × ℝ => z.1.f z.2) (p,Q) (direction D,0)

@[simp] lemma line_zero (D : ℝ) : line D 0 = 0 := by ext <;> simp [line]

lemma line_cont (D : ℝ) : Continuous (line D) := by unfold line; fun_prop

lemma velocity_cont {p : Params} (ho : p.openTurn Q) (D : ℝ) :
    ContinuousAt (fun p => velocity p D Q) p := by
  have hc := (ho.f_joint_smooth.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (direction D,(0:ℝ))))
  exact hc.comp (f := fun p : Params => (p,Q)) (x := p) (continuousAt_id.prodMk_nhds continuousAt_const)

lemma line_deriv (hQ : 64 ≤ Q) (D : ℝ) :
    HasDerivAt (fun a => (line D a).f Q) (velocity 0 D Q) 0 := by
  have hd : HasDerivAt (fun a => (line D a,Q)) (direction D,0) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    have hc := hasDerivAt_const (0:ℝ) (0:ℝ)
    simpa [line,direction] using (hc.prodMk (hc.prodMk (hc.prodMk
      (h.prodMk (h.mul_const D))))).prodMk (hasDerivAt_const 0 Q)
  have hh := ((open_zero hQ).f_joint_smooth.differentiableAt (by simp)).hasFDerivAt
  have hh' : HasFDerivAt (fun z : Params × ℝ => z.1.f z.2)
      (fderiv ℝ (fun z : Params × ℝ => z.1.f z.2) (0,Q)) (line D 0,Q) := by
    rw [line_zero]; exact hh
  exact hh'.comp_hasDerivAt (f := fun a => (line D a,Q)) 0 hd

lemma velocity_ref (hQ : 64 ≤ Q) (hu : Q < S) (D : ℝ) :
    velocity (ref S) D Q = scale S Q * (mass S Q - D * inverse S Q) := by
  have hd : HasDerivAt (fun a => (perturb S 0 1 D a,Q)) (direction D,0) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    have hc := hasDerivAt_const (0:ℝ) (0:ℝ)
    simpa [perturb,direction] using (hc.prodMk ((hasDerivAt_const (0:ℝ) (-c S)).prodMk
      (hc.prodMk (h.prodMk (h.mul_const D))))).prodMk (hasDerivAt_const 0 Q)
  have hh := ((Melnikov.ref_open hQ hu).f_joint_smooth.differentiableAt (by simp)).hasFDerivAt
  have hh' : HasFDerivAt (fun z : Params × ℝ => z.1.f z.2)
      (fderiv ℝ (fun z : Params × ℝ => z.1.f z.2) (ref S,Q)) (perturb S 0 1 D 0,Q) := by
    rw [perturb_zero]; exact hh
  have he := (hh'.comp_hasDerivAt (f := fun a => (perturb S 0 1 D a,Q)) 0 hd).unique (split_variation hQ hu 0 1 D)
  have hw : damp 0 1 D = fun r => 1*(1:ℝ) + (-D)*(1/r) := by
    funext r
    unfold damp
    ring
  unfold velocity mass inverse
  rw [he,hw,moment_linear (by linarith : 0 < S) _ _ _
    (show ContinuousOn (fun _ : ℝ => (1:ℝ)) (Ioi 0) from continuousOn_const) inv_cont]
  ring

lemma velocity_neg (hQ : 64 ≤ Q) (hd : D ≤ floorQ Q/2) :
    velocity 0 D Q < 0 := by
  have ht := (velocity_cont (open_zero hQ) D).tendsto.comp ref_tendsto
  obtain ⟨a,ha,hs⟩ := scale_limit hQ
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto ht (hs.mul_const ((1:ℝ)/2048)) ?_)
    (by linarith)
  filter_upwards [eventually_gt_atTop Q] with S hu
  change velocity (ref S) D Q ≤ _
  rw [velocity_ref hQ hu]
  apply mul_le_mul_of_nonpos_left _ (scale_neg hQ hu).le
  have hh : D*inverse S Q ≤ mass S Q/2 :=
    (mul_le_mul_of_nonneg_right hd (inverse_nonneg hQ hu.le)).trans
      ((mul_le_mul_of_nonneg_left (inverse_upper hQ hu.le) (half_pos (floor_pos Q)).le).trans_eq
        (by have := floor_pos Q; field_simp))
  linarith [mass_uniform hQ hu.le]

lemma velocity_pos (hD : 0 < D) : ∀ᶠ R in atTop, 0 < velocity 0 D R := by
  filter_upwards [high_negative (half_pos hD),eventually_gt_atTop (2048:ℝ)] with R hR h
  have hq : 64 ≤ R := by linarith
  have ht := (velocity_cont (open_zero hq) D).tendsto.comp ref_tendsto
  obtain ⟨a,ha,hs⟩ := scale_limit hq
  refine lt_of_lt_of_le (show 0 < a*(-(1/1024)) by linarith)
    (le_of_tendsto_of_tendsto (hs.mul_const _) ht ?_)
  filter_upwards [eventually_gt_atTop R] with S hu
  change _ ≤ velocity (ref S) D R
  rw [velocity_ref hq hu]
  apply mul_le_mul_of_nonpos_left _ (scale_neg hq hu).le
  linarith [mass_uniform hq hu.le,hR S hu.le,
    second_dominates hq hu.le zero_le_one (by linarith)]

theorem one_change {M : ℝ} (hM : 64 ≤ M) :
    ∃ D R : ℝ, M < R ∧ 0 < D ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), (line D a).f M * (line D a).f R < 0 := by
  have hd := half_pos (floor_pos M)
  obtain ⟨R,hr,hv⟩ := ((eventually_gt_atTop M).and (velocity_pos hd)).exists
  have hq := hM.trans hr.le
  have hl := (Chords.signs_of_deriv_neg (line_deriv hM _) (velocity_neg hM (le_refl (floorQ M/2)))).2
  have hh := (Chords.signs_of_deriv_pos (line_deriv hq _) hv).2
  refine ⟨_,R,hr,hd,?_⟩
  simp only [line_zero,(root_zero hM).2.2,(root_zero hq).2.2] at hl hh
  exact (hl.and hh).mono fun _ h => mul_neg_of_neg_of_pos h.1 h.2

end CrossZero.Melnikov.Base
