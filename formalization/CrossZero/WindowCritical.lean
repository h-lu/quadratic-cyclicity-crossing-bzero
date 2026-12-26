module

public import CrossZero.PeakClassify

@[expose] public section

/-! Uniform critical classification on a bounded product window.
Only the test point needs to belong to the window. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Saddle
variable {C Q R : ℝ} {p : Params}

lemma Window.inward (hw : Window C p R) (hq : 0 < Q) (hr : Q ≤ R) :
    Window C p Q := by
  have hc := (abs_nonneg _).trans hw.1
  refine ⟨le_trans ?_ hw.1,?_⟩
  · rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (abs_nonneg _)
  rcases le_total 0 p.k with hk|hk
  · exact le_trans (mul_le_mul_of_nonneg_left hr hk) hw.2
  exact (mul_nonpos_of_nonpos_of_nonneg hk hq.le).trans hc

def SmallDrift (p : Params) := 0 < p.phaseDefect ∧ 2*|p.δ| ≤ p.phaseDefect
def OpenSpan (p : Params) (x u : ℝ) := x ≤ u ∧ ∀ y ∈ Icc x u, p.openTurn y

lemma SmallDrift.simple (h : SmallDrift p) :
    0 < p.phaseDefect ∧ |p.δ| ≤ p.phaseDefect := ⟨h.1,by linarith [h.1,h.2]⟩

lemma OpenSpan.left (ho : OpenSpan p Q R) : p.openTurn Q := ho.2 _ (left_mem_Icc.mpr ho.1)
lemma OpenSpan.right (ho : OpenSpan p Q R) : p.openTurn R := ho.2 _ (right_mem_Icc.mpr ho.1)

lemma OpenSpan.restrict (ho : OpenSpan p Q R) {x : ℝ} (hx : x ∈ Icc Q R) :
    OpenSpan p x R := ⟨hx.2,fun y hy => ho.2 y (Icc_subset_Icc_left hx.1 hy)⟩

variable {ι : Type*} {U : Ultrafilter ι} {P : ι → Params} {x u : ι → ℝ}

lemma Window.critical
    (hp : Tendsto P (U : Filter ι) (𝓝 0)) (hx : Tendsto x (U : Filter ι) atTop)
    (hw : ∀ᶠ i in (U : Filter ι), Window C (P i) (x i))
    (ha : ∀ᶠ i in (U : Filter ι), 0 ≤ (P i).α)
    (hd : ∀ᶠ i in (U : Filter ι), SmallDrift (P i))
    (ho : ∀ᶠ i in (U : Filter ι), OpenSpan (P i) (x i) (u i))
    (hz : ∀ᶠ i in (U : Filter ι), (P i).D 1 (x i) = 0) :
    ∀ᶠ i in (U : Filter ι), CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  rcases Window.select hp hx (hw.and (ho.mono fun _ hi => hi.left.1)) with ⟨_,_,s⟩|⟨_,s⟩
  · exact (s.directed ((ho.mono fun _ hi => hi.left.passes).and hz) ha hd).mono
      fun _ hi => Or.inl hi
  have hu := tendsto_atTop_mono' _ (ho.mono fun _ hi => hi.1) hx
  have he := (ho.and (high_force hp hu)).mono fun _ hi => hi.2 hi.1.right.1
  have t := s.later (ho.mono fun _ hi => hi.1) he
  exact hz.mp (t.classify ha (hd.mono fun _ hi => hi.simple) s.height ho)

def WindowRule (C M : ℝ) (p : Params) :=
  ∀ Q R : ℝ, M < Q → Window C p Q → 0 ≤ p.α → SmallDrift p → OpenSpan p Q R →
    p.D 1 Q = 0 → CriticalLast (p.D 1) p.signedPhase R Q

theorem window_rule (C : ℝ) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), WindowRule C M p := by
  have h : ∀ᶠ z in (𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ), ∀ R,
      Window C z.1 z.2 ∧ 0 ≤ z.1.α ∧ SmallDrift z.1 ∧ OpenSpan z.1 z.2 R ∧ z.1.D 1 z.2 = 0 →
      CriticalLast (z.1.D 1) z.1.signedPhase R z.2 := by
    apply Peak.by_ultra_forall
    intro U hU u hv
    exact Window.critical (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU)
      (hv.mono fun _ hi => hi.1) (hv.mono fun _ hi => hi.2.1) (hv.mono fun _ hi => hi.2.2.1)
      (hv.mono fun _ hi => hi.2.2.2.1) (hv.mono fun _ hi => hi.2.2.2.2)
  obtain ⟨A,hA,B,hB,hs⟩ := mem_prod_iff.mp h
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨max 256 m,le_max_left ..,?_⟩
  filter_upwards [hA] with p hp Q R hQ hw ha hd ho hz
  exact hs (a := (p,Q)) ⟨hp,hm _ ((le_max_right ..).trans hQ.le)⟩ R ⟨hw,ha,hd,ho,hz⟩

end CrossZero.UpperArc
