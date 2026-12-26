module

public import CrossZero.SmoothHit

@[expose] public section

/-! Uniform control of the *whole* variable-duration flight. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

variable {X : ℝ → QuadField} {z : ℝ → Plane} {T : ℝ → ℝ} {γ : ℝ → Plane}

lemma along_unit {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Icc (0:ℝ) 1) :
    u*t ∈ Icc 0 t := ⟨mul_nonneg hu.1 ht,mul_le_of_le_one_left ht hu.2⟩

theorem Segment.along (h : Segment (X 0) γ (T 0)) (hz : γ 0 = z 0) (ht : 0 < T 0)
    (hX : ContinuousAt X 0) (h₀ : ContinuousAt z 0) (hT : ContinuousAt T 0)
    {P : ℝ → Plane → Prop}
    (hp : ∀ t ∈ Icc 0 (T 0), ∀ᶠ w : ℝ × Plane in 𝓝 (0,γ t), P w.1 w.2) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ η : ℝ → Plane, Segment (X a) η (T a) → η 0 = z a →
      ∀ t ∈ Icc 0 (T a), P a (η t) := by
  obtain ⟨l,r,hl,hr,u,Φ,_,he⟩ := h.flow ht hz
  have hi := hX.prodMk_nhds h₀
  let ψ (a t : ℝ) := Φ.flow (X a,z a) t
  have hall : ∀ᶠ a in 𝓝 (0:ℝ), ∀ b ∈ Icc (0:ℝ) 1, P a (ψ a (b*T a)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have ht' := along_unit ht.le hb
    have hs : ContinuousAt (fun v : ℝ × ℝ => v.2 * T v.1) (0,b) :=
      continuousAt_snd.mul (hT.comp (x := (0,b)) continuousAt_fst)
    have h₁ : ContinuousAt (fun v : ℝ × ℝ => (X v.1,z v.1)) (0,b) :=
      hi.comp (continuous_fst.tendsto ((0:ℝ),b))
    have h₂ : ContinuousAt (fun v : ℝ × ℝ => ψ v.1 (v.2 * T v.1)) (0,b) :=
      (Φ.flow_joint_contDiffAt _ ⟨hl.trans_le ht'.1,ht'.2.trans_lt hr⟩).continuousAt.tendsto.comp
        (hs.prodMk_nhds h₁)
    have h₃ := (show ContinuousAt (fun v : ℝ × ℝ => (v.1,ψ v.1 (v.2 * T v.1))) (0,b)
      from continuousAt_fst.prodMk_nhds h₂).tendsto
    have h₄ := hp _ ht'
    rw [← he _ ht'] at h₄
    exact h₃.eventually h₄
  filter_upwards [hall,hi.eventually Φ.flow_zero,hi.eventually Φ.flow_hasDerivAt,
    hT.eventually (Ioo_mem_nhds ht hr)] with a ha hz' hd hs η hη hη₀ t hmem
  have hseg : Segment (X a) (ψ a) (T a) :=
    fun s h' => hd s ⟨hl.trans_le h'.1,h'.2.trans_lt hs.2⟩
  have hb : t/T a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hmem.1 hs.1.le,(div_le_one hs.1).mpr hmem.2⟩
  have hf := ha _ hb
  rw [div_mul_cancel₀ _ hs.1.ne'] at hf
  rwa [hη.unique hseg (hη₀.trans hz'.symm) hmem hmem]

end CrossZero
