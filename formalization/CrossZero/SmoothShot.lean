module

public import CrossZero.FlightDet

@[expose] public section

/-! Smooth dependence on (B,k,α,b,δ,Q) at a transverse bottom passage.
A high closed shot always has this property for both signs. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

lemma upperTurn_deriv {Q : ℝ} (δ : ℝ) (hQ : Q ≠ 0) :
    HasDerivAt (upperTurn δ) (δ / Q^2,1) Q := by
  have h := hasDerivAt_id' Q
  refine (((hasDerivAt_const Q (-δ)).div h hQ).prodMk (h.sub_const 1)).congr_deriv ?_
  simp

namespace Params
variable {p : Params} {Q σ : ℝ}

theorem field_smooth : ContDiff ℝ (⊤ : ℕ∞) field := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : Params => QuadField.toFinCLE p.field) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ (⊤ : ℕ∞) (fun p : Params => QuadField.toFin p.field i)
    fin_cases i <;> simp [QuadField.toFin,field,Y,chartField,B,k,α,b,δ] <;> fun_prop
  simpa [Function.comp_def] using QuadField.toFinCLE.symm.contDiff.comp he

def init (σ : ℝ) (v : Params × ℝ) : Initial := (σ • v.1.field, upperTurn v.1.δ v.2)

lemma init_smooth (σ : ℝ) (hQ : Q ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (init σ) (p,Q) := by
  unfold init
  refine ContDiffAt.prodMk ?_ ?_
  · exact (contDiffAt_const (c := σ)).smul (field_smooth.contDiffAt.comp _ contDiffAt_fst)
  · unfold upperTurn δ
    fun_prop (disch := exact hQ)

def transShot (p : Params) (σ Q : ℝ) : Prop :=
  Q ≠ 0 ∧ σ ≠ 0 ∧ Clear (σ • p.field) (upperTurn p.δ Q) ∧
    0 < (p.field.eval (p.shot σ Q).2).1

lemma transShot.smooth (h : p.transShot σ Q) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Params × ℝ => v.1.shot σ v.2) (p,Q) ∧
      ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1.transShot σ v.2 := by
  have hv : ((σ • p.field).eval (bottomHit (init σ (p,Q))).2).1 ≠ 0 := by
    rw [QuadField.eval_smul,Prod.smul_fst,smul_eq_mul]
    exact mul_ne_zero h.2.1 h.2.2.2.ne'
  obtain ⟨hc,he⟩ := h.2.2.1.smooth hv
  have hi := init_smooth (p := p) σ h.1
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Params × ℝ => v.1.shot σ v.2) (p,Q) :=
    hc.comp (f := init σ) (g := bottomHit) _ hi
  have hvel := (continuousAt_quadField_eval_comp
    (field_continuous.continuousAt.comp continuousAt_fst) hs.snd.continuousAt).fst
  refine ⟨hs,?_⟩
  filter_upwards [hi.continuousAt.eventually he,continuousAt_snd.eventually_ne h.1,
    hvel.eventually (lt_mem_nhds h.2.2.2)] with v he' hn hv'
  exact ⟨hn,h.2.1,he',hv'⟩

lemma transShot.arrival_smooth (h : p.transShot σ Q) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Params × ℝ => v.1.arrival σ v.2) (p,Q) :=
  contDiffAt_const.add h.smooth.1.snd.snd

lemma transShot.hits (h : p.transShot σ Q) :
    FirstHit (σ • p.field) (upperTurn p.δ Q) Bottom (p.shot σ Q).1 (0,p.arrival σ Q - 1) :=
  shot_spec h.2.2.1.reaches

lemma transShot.local_hits (h : p.transShot σ Q) :
    ∀ᶠ u in 𝓝 Q, FirstHit (σ • p.field) (upperTurn p.δ u) Bottom
      (p.shot σ u).1 (0,p.arrival σ u - 1) :=
  ((tendsto_const_nhds (x := p)).prodMk_nhds tendsto_id).eventually
    (h.smooth.2.mono fun _ h' => h'.hits)

lemma transShot.smooth_at (h : p.transShot σ Q) :
    ContDiffAt ℝ (⊤ : ℕ∞) (p.arrival σ) Q ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (p.shot σ u).1) Q :=
  ⟨h.arrival_smooth.comp (f := fun u => (p,u)) Q (by fun_prop),
    h.smooth.1.fst.comp (f := fun u => (p,u)) Q (by fun_prop)⟩

theorem high_transverse :
    ∀ᶠ p : Params in 𝓝 0, ∀ Q : ℝ, 64 < Q → p.root Q →
      p.transShot 1 Q ∧ p.transShot (-1) Q := by
  filter_upwards [eventually_small,root_clear] with p hs hc Q hQ hr
  obtain ⟨hl,hv⟩ := hc Q hQ hr
  obtain ⟨a,b⟩ := hr.2.1.hits
  have e : p.FR Q = p.FL Q := (sub_eq_zero.mp hr.2.2).symm
  rw [e] at b
  have hne : upperTurn p.δ Q ≠ (0,p.FL Q - 1) := by
    intro he
    have hu := a.2.1.2
    rw [← he,q_upperTurn] at hu
    linarith
  obtain ⟨Γ,hΓ,hz,hw⟩ := a.close b hne
  have hp := hΓ.q_pos_of_high ⟨_,hz,by rw [q_upperTurn]; linarith⟩
  have hvel := bottom_velocity (p := p) (abs_le.mp hs.2.1).2 a.2.1.1
    ⟨(hp _ hw).le,a.2.1.2.le⟩
  refine ⟨⟨hr.1.1.ne',one_ne_zero,by simpa using hl,?_⟩,⟨hr.1.1.ne',by norm_num,hv,?_⟩⟩
  · unfold shot
    rw [one_smul,a.eq_hit]
    exact hvel
  · have heq : p.shot (-1) Q = ((p.shot (-1) Q).1,(0,p.FL Q - 1)) := b.eq_hit
    rw [heq]
    exact hvel

end Params
end CrossZero
