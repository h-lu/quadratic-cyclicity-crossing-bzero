module

public import CrossZero.SaddleArcs

@[expose] public section

/-! Backward travel from the incoming section to a regular high turn. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

def FromTop (p : Params) (z : Plane) (Q : ℝ) : Prop :=
  ∃ T > 0, ∃ γ, Segment ((-1:ℝ) • p.field) γ T ∧ γ 0 = z ∧
    γ T = upperTurn p.δ Q ∧ ∀ s ∈ Icc 0 T, 0 < q (γ s) ∧ ¬ ClosedBottom (γ s)

variable {d a : ℝ}

set_option maxHeartbeats 700000 in
theorem upper_flight (h : Power.Negative.small d) (ha : a ∈ Ioo (-rad d) 0) :
    ∃ Q : Params × Plane → ℝ,
      Q (ref d,a,arc d a-1) = top d ∧
      ContDiffAt ℝ (⊤:ℕ∞) Q (ref d,a,arc d a-1) ∧
      ∀ᶠ z in 𝓝 (ref d,a,arc d a-1), FromTop z.1 z.2 (Q z) := by
  obtain ⟨T,hT,γ,hγ,h0,h1,hP⟩ := upper_arc h ha
  let w : Params × Plane := (ref d,a,arc d a-1)
  let ψ : Params × Plane → Initial := fun z => ((-1:ℝ) • z.1.field,z.2)
  have hψ : ContDiffAt ℝ (⊤:ℕ∞) ψ w :=
    ((contDiffAt_const (c := (-1:ℝ))).smul (Params.field_smooth.contDiffAt.comp w
      (f := Prod.fst) contDiffAt_fst)).prodMk contDiffAt_snd
  obtain ⟨l,r,hl,hr,u,Φ,_,hΦ⟩ := hγ.flow hT h0
  let F : (Params × Plane) × ℝ → Plane := fun z => Φ.flow (ψ z.1) z.2
  have hc (s) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ (⊤:ℕ∞) F (w,s) := by
    have he := Φ.flow_joint_contDiffAt s ⟨hl.trans_le hs.1,hs.2.trans_lt hr⟩
    exact he.comp (w,s) (f := fun z => (z.2,ψ z.1))
      (contDiffAt_snd.prodMk (hψ.comp (w,s) (f := Prod.fst) contDiffAt_fst))
  have ht := right_mem_Icc.mpr hT.le
  have he : F (w,T) = (0,top d-1) := (hΦ T ht).trans h1
  have hq : q (F (w,T)) = top d := by simp [he,q]
  have hp : 0 < top d := by linarith [top_large h]
  let G : (Params × Plane) × ℝ → ℝ := fun z => (F z).1 + z.1.1.δ / q (F z)
  have hg : ContDiffAt ℝ (⊤:ℕ∞) G (w,T) := by
    have hd : ContDiffAt ℝ (⊤:ℕ∞) (fun z : (Params × Plane) × ℝ => z.1.1.δ) (w,T) := by
      unfold Params.δ; fun_prop
    exact (hc T ht).fst.add (hd.div (contDiffAt_const.add (hc T ht).snd)
      (show q (F (w,T)) ≠ 0 from hq.trans_ne hp.ne'))
  have eg : G (w,T) = 0 := by simp [G,he,show w.1.δ = 0 from rfl]
  have hdg : HasDerivAt (fun t => G (w,t)) (top d-1) T := by
    have e : (fun s => G (w,s)) = (fun s => (F (w,s)).1) := by
      ext s; simp [G,show w.1.δ = 0 from rfl]
    rw [e]
    have hd : HasDerivAt (fun s => (F (w,s)).1)
        (((-1:ℝ) • (ref d).field).eval (F (w,T))).1 T :=
      deriv_x (Φ.flow_hasDerivAt.self_of_nhds T ⟨hl.trans hT,hr⟩)
    apply hd.congr_deriv
    rw [he,QuadField.eval_smul,field,ref_X,Prod.smul_fst,smul_eq_mul]
    ring
  have hn : top d - 1 ≠ 0 := by linarith [top_large h]
  obtain ⟨τ,hτ,hcτ,hgτ,_⟩ := implicit_time hg eg hdg hn
  let V := fun z => F (z,τ z)
  have hv : ContDiffAt ℝ (⊤:ℕ∞) V w :=
    (hc (τ w) (by rwa [hτ])).comp _ (f := fun z => (z,τ z)) (contDiffAt_id.prodMk hcτ)
  refine ⟨fun z => q (V z), by change q (F (w,τ w)) = _; rw [hτ]; exact hq,contDiffAt_const.add hv.snd,?_⟩
  have htp : 0 < τ w := hτ.symm ▸ hT
  have htr : τ w < r := hτ.symm ▸ hr
  have hA : ∀ᶠ z in 𝓝 w, ∀ t ∈ Icc 0 (τ z), 0 < q (F (z,t)) ∧ ¬ ClosedBottom (F (z,t)) := by
    apply eventually_varying_interval hcτ.continuousAt htp
    rw [hτ]
    intro t ht'
    have he' : F (w,t) = γ t := hΦ _ ht'
    have hm : ∀ᶠ v in 𝓝 (γ t), 0 < q v ∧ ¬ ClosedBottom v :=
      (continuous_q.continuousAt.eventually (lt_mem_nhds (hP t ht').1)).and
        (isClosed_closedBottom.isOpen_compl.eventually_mem (hP t ht').2)
    rw [← he'] at hm
    exact (hc _ ht').continuousAt.eventually hm
  filter_upwards [hcτ.continuousAt.eventually (Ioo_mem_nhds htp htr),
    hψ.continuousAt.eventually Φ.flow_zero,hψ.continuousAt.eventually Φ.flow_hasDerivAt,
    hgτ,hA] with z hz h₀ hdz hgz hAz
  refine ⟨τ z,hz.1,Φ.flow (ψ z),fun t ht' => hdz t ⟨hl.trans_le ht'.1,ht'.2.trans_lt hz.2⟩,
    h₀,?_,hAz⟩
  change V z = upperTurn z.1.δ (q (V z))
  change (V z).1 + z.1.δ / q (V z) = 0 at hgz
  apply Prod.ext
  · rw [upperTurn,neg_div]
    exact eq_neg_of_add_eq_zero_left hgz
  · simp [upperTurn,q]

end CrossZero.Saddle
