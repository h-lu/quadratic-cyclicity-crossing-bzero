module

public import CrossZero.CuspAperture

@[expose] public section

/-! Fixed cutoffs, with the reciprocal height retained as a coordinate
when taking closures. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

def Positive (x : Space) : Prop := 0 < x.2.2 ∧ bound x.1 x.2.1 x.2.2 = 3

def InRange (ε M : ℝ) (x y : Space) : Prop :=
  ‖chosen x y.1 y.2.1‖ < ε ∧ M < y.2.2 ∧ Solves x y

def Unique (ε M : ℝ) (x : Space) := ∃! y : Space, InRange ε M x y

def records : Set (Params × ℝ) :=
  {w | Row w.1 ∧ 0 < w.2 ∧ Triple w.1 w.2⁻¹}

/-- Exclusion of a boundary accumulation at a base point of the positive sector. -/
def ClosedHigh : Prop :=
  ∀ᶠ w in 𝓝 (0 : Params × ℝ), Row w.1 → w ∈ closure records →
    0 < w.2 ∧ Triple w.1 w.2⁻¹

def RankedHigh : Prop :=
  ∀ᶠ w in (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)), Row w.1 → Triple w.1 w.2 →
    Rank (base w.1) (vars w.1 w.2)

def anchor (h : ℝ) : Space := (0,-h^2,h)

def AnchorCount : Prop :=
  ∀ᶠ z : ℝ × ℝ in (𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℝ)),
    ∀ᶠ h in 𝓝[>] (0:ℝ), Unique z.1 z.2 (anchor h)

lemma close_base : ∀ᶠ x in 𝓝 (0:Space), Positive x → ∀ b δ, Row (chosen x b δ) := by
  filter_upwards [thin_gap] with x ht hx b δ
  refine ⟨hx.1,?_,hx.2⟩
  change Bstar x.2.1 < x.1
  have hn := hx.2
  unfold bound at hn
  split at hn
  next h => exact h.2.2
  split at hn
  next h => exact ht h.2.1 h.2.2.2
  split_ifs at hn <;> contradiction

lemma close_all (hε : 0 < ε) (hM : 0 < M) :
    ∀ᶠ x in 𝓝 (0:Space), ∀ (p : Params) (Q : ℝ), base p = x → 0 < Q → Tight p Q →
      ‖p‖ < ε ∧ M < Q := by
  filter_upwards [(continuous_norm.tendsto (0:Space)).eventually (gt_mem_nhds
    (by simpa : ‖(0:Space)‖ < ε)),width_small.eventually (gt_mem_nhds
      (lt_min hε (inv_pos.mpr hM)))] with x hx hw p Q he hq ht
  subst x
  obtain ⟨hb,hd,hu⟩ := ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw
  refine ⟨?_,(inv_lt_inv₀ hq hM).mp (hu.trans h₂)⟩
  simp only [base,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hx ⊢
  exact ⟨hx.1,hx.2.1,hx.2.2,hb.trans h₁,hd.trans h₁⟩

structure Cutoffs (ε M : ℝ) : Prop where
  small : 0 < ε
  large : 256 ≤ M
  regular : ∀ p : Params, ∀ Q, ‖p‖ ≤ ε → M ≤ Q → Row p → Triple p Q →
    Tight p Q ∧ Splits p Q ∧ LocalBranch (base p) (vars p Q) ∧
      deriv (deriv (p.D 1)) Q ≠ 0
  closed : ∀ p : Params, ∀ z : ℝ, ‖p‖ ≤ ε → z ∈ Icc 0 M⁻¹ →
    Row p → (p,z) ∈ closure records → 0 < z ∧ Triple p z⁻¹

lemma cutoff_near (hr : RankedHigh) (he : ClosedHigh) :
    ∀ᶠ z : ℝ × ℝ in (𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℝ)), Cutoffs z.1 z.2 := by
  obtain ⟨_,_,ho⟩ := oriented_high
  obtain ⟨S,hS,T,hT,hst⟩ := mem_prod_iff.mp ((tight.and hr).and ho)
  obtain ⟨a,ha,h₁⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hT
  obtain ⟨b,hb,h₂⟩ := Metric.mem_nhds_iff.mp he
  have ht : ∀ᶠ z : ℝ × ℝ in (𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℝ)),
      z.1 ∈ Ioo 0 (min a b) ∧ max 256 m ≤ z.2 ∧ z.2⁻¹ < b :=
    (tendsto_fst.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min ha hb)))).and
      ((tendsto_snd.eventually (eventually_ge_atTop _)).and
        (tendsto_snd.eventually (tendsto_inv_atTop_zero.eventually (gt_mem_nhds hb))))
  filter_upwards [ht] with z hz
  obtain ⟨hza,hzb⟩ := lt_min_iff.mp hz.1.2
  refine ⟨hz.1.1,(le_max_left ..).trans hz.2.1,?_,?_⟩
  · intro p Q hp hq r h
    have hps : p ∈ S := h₁ (by simpa only [mem_ball,dist_zero_right] using hp.trans_lt hza)
    have hv := hst (a := (p,Q)) ⟨hps,hm Q ((le_max_right ..).trans (hz.2.1.trans hq))⟩
    have H := hv.2 r h
    have hR := hv.1.2 r h
    have hN : Nondegenerate (base p) (vars p Q) := ⟨hR,H.pos.ne'⟩
    exact ⟨hv.1.1 ⟨r,h⟩,H.split hR,hN.branch h,H.pos.ne'⟩
  intro p t hp ht
  apply h₂ (a := (p,t))
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact max_lt (hp.trans_lt hzb) (ht.2.trans_lt hz.2.2)

end CrossZero.Cusp
