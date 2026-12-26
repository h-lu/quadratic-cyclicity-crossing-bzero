module

public import CrossZero.Shooting

@[expose] public section

/-! Persistence of the first event. Compactness is applied on the
*entire* varying time interval, with its endpoints included. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Scalar implicit time, including uniqueness on a product neighborhood. -/
theorem implicit_time {F : E × ℝ → ℝ} {x : E} {T v : ℝ}
    (hc : ContDiffAt ℝ (⊤ : ℕ∞) F (x,T)) (he : F (x,T) = 0)
    (hd : HasDerivAt (fun t => F (x,t)) v T) (hv : v ≠ 0) :
    ∃ τ : E → ℝ, τ x = T ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ x ∧
      (∀ᶠ p in 𝓝 x, F (p,τ p) = 0) ∧
      (∀ᶠ z in 𝓝 (x,T), F z = 0 ↔ τ z.1 = z.2) := by
  have hin : HasFDerivAt (fun t : ℝ => (x,t)) (ContinuousLinearMap.inr ℝ E ℝ) T :=
    ((hasFDerivAt_const x T).prodMk (hasFDerivAt_id T)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have hi : (fderiv ℝ F (x,T) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    exact (((hc.differentiableAt (by simp)).hasFDerivAt.comp T hin).hasDerivAt.unique hd).trans_ne hv
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · simpa only [he] using hc.eventually_apply_implicitFunction hn hi
  · simpa only [he] using hc.eventually_apply_eq_iff_implicitFunction hn hi

end

section
variable {A : Type*} [TopologicalSpace A] {a : A} {τ : A → ℝ}

lemma eventually_varying_interval {P : A → ℝ → Prop}
    (ht : ContinuousAt τ a) (ht0 : 0 < τ a)
    (h : ∀ t ∈ Icc 0 (τ a), ∀ᶠ z in 𝓝 (a,t), P z.1 z.2) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 (τ b), P b t := by
  have he : ∀ᶠ b in 𝓝 a, ∀ s ∈ Icc (0:ℝ) 1, P b (s * τ b) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hst : s * τ a ∈ Icc 0 (τ a) :=
      ⟨mul_nonneg hs.1 ht0.le,mul_le_of_le_one_left ht0.le hs.2⟩
    have hc : ContinuousAt (fun z : A × ℝ => (z.1,z.2*τ z.1)) (a,s) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (ht.comp continuousAt_fst))
    exact hc.eventually (h _ hst)
  filter_upwards [he,ht.eventually (lt_mem_nhds ht0)] with b hb hp t htb
  have ht' : t/τ b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg htb.1 hp.le,(div_le_one hp).mpr htb.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using hb _ ht'

lemma isClosed_closedBottom : IsClosed {z | ClosedBottom z} := by
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_q continuous_const)

/-- No new earlier bottom hit can enter a compact part of the flight,
and there is just one zero near the final time. -/
lemma eventually_no_earlier {F : A × ℝ → Plane} (ht : ContinuousAt τ a)
    (ht0 : 0 < τ a) (hc : ∀ t ∈ Icc 0 (τ a), ContinuousAt F (a,t))
    (hno : ∀ t ∈ Ico 0 (τ a), ¬ ClosedBottom (F (a,t)))
    (hu : ∀ᶠ z in 𝓝 (a,τ a), (F z).1 = 0 ↔ τ z.1 = z.2) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Ico 0 (τ b), ¬ ClosedBottom (F (b,t)) := by
  have he : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 (τ b), ClosedBottom (F (b,t)) → τ b = t := by
    apply eventually_varying_interval ht ht0
    intro t hi
    rcases hi.2.eq_or_lt with h|h
    · subst t
      exact hu.mono fun _ he' h' => he'.mp h'.1
    · have hn : F (a,t) ∈ {z | ClosedBottom z}ᶜ := hno t ⟨hi.1,h⟩
      filter_upwards [(hc t hi).eventually (isClosed_closedBottom.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun h' => (hz h').elim
  filter_upwards [he] with b hb t hi hn
  exact hi.2.ne' (hb _ ⟨hi.1,hi.2.le⟩ hn)

end
end CrossZero
