module

public import CrossZero.ReflectFlight
public import CrossZero.OrientationField

@[expose] public section

/-! The signed derivative test is invariant under reflection and
time reversal. This includes zero or undefined total derivatives. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Saddle
variable {p : Params} {Q : ℝ}

lemma rev_zero : rev 0 = 0 := by simp [rev,Params.B,Params.k,Params.α,Params.b,Params.δ]
lemma rev_origin : Tendsto rev (𝓝 0) (𝓝 0) := by
  simpa only [rev_zero] using (rev_smooth (n := 1)).continuous.tendsto 0

lemma rev_passes (h : p.passes Q) : (rev p).passes Q := by
  have hv : FirstHit ((1:ℝ) • p.field) (upperTurn p.δ Q) Bottom (p.shot 1 Q).1 (0,p.FL Q-1) :=
    by simpa only [one_smul] using h.hits.1
  exact ⟨by simpa only [neg_neg,one_smul] using (reflect_hit h.hits.2).reaches,(reflect_hit hv).reaches⟩

lemma rev_D (p : Params) (d : ℝ) : (rev p).D d = -p.D d := by
  ext Q
  simp only [Params.D,FR_eq,rev_rev,Pi.neg_apply]
  rw [← inv_div,Real.log_inv,mul_neg]

lemma rev_phase (p : Params) : (rev p).phaseDefect = p.phaseDefect := by
  change |-p.b + -p.α*q₀ p.k| + |-p.α| * |p.B - Bstar p.k| = _
  rw [neg_mul,← neg_add,abs_neg,abs_neg]
  rfl

lemma rev_directed : (rev p).directed Q ↔ p.directed Q := by
  rw [Params.directed,Params.directed,rev_D,deriv.neg,
    show (rev p).signedPhase = -p.signedPhase from neg_mul _ _,neg_mul_neg]

end CrossZero.Saddle
