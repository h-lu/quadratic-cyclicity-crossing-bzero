module

public import CrossZero.FlowCutoff

@[expose] public section

/-! The parameter is retained as a frozen coordinate, and scaled
back only after differentiating the graph transform. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : ℕ} {K : Set E} {W : P × E × F → E × F} {ε : ℝ}

def Base.freeze (b : Base E) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Base (P × E) where
  D := (0 : P × E →L[ℝ] P).prod (b.D.comp (ContinuousLinearMap.snd ℝ P E))
  A t := (ContinuousLinearMap.fst ℝ P E).prod ((b.A t).comp (ContinuousLinearMap.snd ℝ P E))
  initial x := by simp [b.initial]
  evolve x t := (hasDerivAt_const t x.1).prodMk (b.evolve x.2 t)
  upper x t ht := max_le_max le_rfl (b.upper x.2 t ht)
  lower x t ht := by
    change max ‖x.1‖ ‖x.2‖ ≤ Real.exp t * max ‖x.1‖ ‖b.A t x.2‖
    apply max_le
    · exact le_trans (le_max_left _ _) (le_mul_of_one_le_left
        ((norm_nonneg _).trans (le_max_left _ _)) (Real.one_le_exp ht))
    · exact (b.lower x.2 t ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (Real.exp_pos _).le)

def extend (W : P × E × F → E × F) (q : ℝ × (P × E) × F) : (P × E) × F :=
  let w := W (q.1 • q.2.1.1,q.2.1.2,q.2.2)
  ((0,w.1),w.2)

def sectionTangent (W : P × E × F → E × F) (u : P × E → F) (p : P) (x : E) : Prop :=
  fderiv ℝ u (p,x) (0,(W (p,x,u (p,x))).1) = (W (p,x,u (p,x))).2

lemma rescale {a : ℝ} (ha : a ≠ 0) {u : P × E → F} (hu : Differentiable ℝ u)
    {p : P} {x : E} (ht : Tangent (fieldAt (extend W) a) u (a⁻¹ • p,x)) :
    sectionTangent W (fun q => u (a⁻¹ • q.1,q.2)) p x := by
  let A : P × E →L[ℝ] P × E := (a⁻¹ • ContinuousLinearMap.fst ℝ P E).prod
    (ContinuousLinearMap.snd ℝ P E)
  have hd : fderiv ℝ (fun q : P × E => u (a⁻¹ • q.1,q.2)) (p,x) =
      (fderiv ℝ u (a⁻¹ • p,x)).comp A :=
    ((hu (A (p,x))).hasFDerivAt.comp (p,x) A.hasFDerivAt).fderiv
  unfold sectionTangent
  rw [hd]
  simpa [A,Tangent,fieldAt,extend,smul_inv_smul₀ ha] using ht

structure Section (W : P × E × F → E × F) (K : Set E) (n : ℕ) (ε : ℝ)
    (u : P × E → F) : Prop where
  smooth : ContDiff ℝ n u
  bound : ∀ p x, ‖u (p,x)‖ ≤ ε
  law : ∀ᶠ p in 𝓝 (0:P), ∀ x ∈ K, sectionTangent W u p x ∧
    ∀ v, ‖v‖ ≤ ε → W (p,x,v) = 0 → u (p,x) = v

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem param_graph (b : Base E) (hK : IsCompact K) (hε : 0 < ε)
    (hs : ∀ x ∈ K, ∀ v : F, ‖v‖ ≤ ε → ContDiffAt ℝ (n+1 : ℕ) W (0,x,v))
    (h0 : ∀ x ∈ K, ∀ v : F, ‖v‖ ≤ ε → W (0,x,v) = (b.D x,v)) :
    ∃ u, Section W K (n+1) ε u := by
  have hk := (isCompact_closedBall (0:P) 1).prod hK
  have hh (x) (hx : x ∈ closedBall (0:P) 1 ×ˢ K) (v : F) (hv : ‖v‖ ≤ ε) :
      ContDiffAt ℝ (n+1 : ℕ) (extend W) (0,x,v) := by
    let g (q : ℝ × (P × E) × F) := (q.1 • q.2.1.1,q.2.1.2,q.2.2)
    have hw : ContDiffAt ℝ (n+1 : ℕ) W (g (0,x,v)) := by
      simpa [g] using hs _ hx.2 v hv
    have hd := hw.comp (f := g) (0,x,v) (by unfold g; fun_prop)
    exact (contDiffAt_const.prodMk hd.fst).prodMk hd.snd
  have hz (x) (hx : x ∈ closedBall (0:P) 1 ×ˢ K) (v : F) (hv : ‖v‖ ≤ ε) :
      extend W (0,x,v) = ((b.freeze P).D x,v) := by
    simp [extend,Base.freeze,h0 _ hx.2 v hv]
  obtain ⟨a,ha,u,hu,_,hb,ht⟩ :=
    (eventually_mem_nhdsWithin.and ((local_graph (b.freeze P) hk hε hh hz).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).exists
  have ha' : a ≠ 0 := ne_of_gt ha
  refine ⟨fun q => u (a⁻¹ • q.1,q.2),hu.comp (f := fun q : P × E => (a⁻¹ • q.1,q.2))
    (by fun_prop),fun _ _ => hb _,?_⟩
  have hc : ContinuousAt (fun p : P => a⁻¹ • p) 0 := by fun_prop
  have hh : ∀ᶠ p in 𝓝 (0:P), a⁻¹ • p ∈ closedBall (0:P) 1 :=
    hc.eventually (by dsimp only; rw [smul_zero]; exact closedBall_mem_nhds (0:P) zero_lt_one)
  filter_upwards [hh] with p hp x hx
  have hh' := ht (a⁻¹ • p,x) ⟨hp,hx⟩
  refine ⟨rescale ha' (hu.differentiable (by simp)) hh'.1,fun v hv h => hh'.2 v hv ?_⟩
  simp [extend,smul_inv_smul₀ ha',h]

end CrossZero.Fiber
