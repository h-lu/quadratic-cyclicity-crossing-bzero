module

public import CrossZero.ZeroSharp

@[expose] public section

/-! Every finite turn Q ≥ 64 is in the genuine open domain at the
limiting parameter. The logarithmic potential is coercive at both ends. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov
namespace Base

lemma ref_one : ref 1 = (0:Params) := by ext <;> simp [ref,c]

lemma V_one (u : ℝ) : V 1 u = u-log u := by simp [V,c]

def oval (Q : ℝ) : Orbit := {z | 0 < q z ∧ E 1 z = V 1 Q}

variable {Q σ : ℝ} {z : Plane}

lemma log_half (h : 0 < Q) : log Q ≤ Q/2 := by
  have h₁ := log_le_sub_one_of_pos (half_pos h)
  rw [log_div h.ne' (by norm_num)] at h₁
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma height (hQ : 64 ≤ Q) (hz : z ∈ oval Q) : q z ∈ Icc (floorQ Q) (2*Q) := by
  have he : z.1^2/2 + V 1 (q z) = V 1 Q := hz.2
  rw [V_one,V_one] at he
  have h₀ := log_nonneg (show 1 ≤ Q by linarith)
  constructor
  · rw [floorQ,← Real.le_log_iff_exp_le hz.1]
    linarith [sq_nonneg z.1,hz.1]
  linarith [sq_nonneg z.1,log_half hz.1]

lemma compact (hQ : 64 ≤ Q) : IsCompact (oval Q) := by
  let K : Orbit := Icc (-Q) Q ×ˢ Icc (floorQ Q - 1) (2*Q - 1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp {z : Plane} (hz : z ∈ K) : 0 < q z := by
    unfold q
    linarith [floor_pos Q,hz.2.1]
  have hc : ContinuousOn (E 1) K := by
    intro z hz
    exact ((show ContinuousAt (fun z : Plane => z.1^2/2) z by fun_prop).add
      ((V_deriv 1 (hp hz)).continuousAt.comp continuous_q.continuousAt)).continuousWithinAt
  have he : oval Q = K ∩ (E 1) ⁻¹' {V 1 Q} := by
    ext z
    refine ⟨fun hz => ⟨?_,hz.2⟩,fun h => ⟨hp h.1,h.2⟩⟩
    have hq := height hQ hz
    have ha : z.1^2/2 + V 1 (q z) = V 1 Q := hz.2
    rw [V_one,V_one] at ha
    have hx : |z.1| ≤ Q := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ Q),sq_abs]
      nlinarith [log_nonneg (show 1 ≤ Q by linarith),log_le_sub_one_of_pos hz.1]
    have hq' := hq.1
    have hq'' := hq.2
    unfold q at hq' hq''
    exact ⟨abs_le.mp hx,by constructor <;> linarith⟩
  rw [he]
  exact hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_singleton) inter_subset_left

lemma wide (hQ : 64 ≤ Q) (hz : z ∈ oval Q)
    (hl : 1/2 ≤ q z) (hh : q z ≤ 4) : 4 < |z.1| := by
  have he : z.1^2/2 + V 1 (q z) = V 1 Q := hz.2
  rw [V_one,V_one] at he
  have hu := log_le_log (by norm_num : (0:ℝ)<1/2) hl
  rw [one_div,log_inv] at hu
  rw [← sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 4) (abs_nonneg z.1),sq_abs]
  linarith [log_half (show 0 < Q by linarith),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma turn (hQ : 64 ≤ Q) (hσ : σ ≠ 0) (hz : z ∈ oval Q) (hv : (ref 1).vel σ z = 0) :
    (q z < 1/2 ∧ 0 < (ref 1).acc σ z) ∨ (4 < q z ∧ (ref 1).acc σ z < 0) := by
  have hp := hz.1
  have hx : z.1 = 0 := by
    change σ * (z.1 * q z + 0) = 0 at hv
    simpa [hσ,hp.ne'] using hv
  simp only [Params.acc,ref_eval,hx,zero_mul,add_zero]
  have hh : force 1 (q z) = 1 - q z := by simp [force,c]
  rw [hh]
  rcases lt_or_ge (q z) (1/2) with hl|hl
  · exact .inl ⟨hl,mul_pos (sq_pos_of_ne_zero hσ) (mul_pos (by linarith) hp)⟩
  have hu : 4 < q z := by
    by_contra! hu
    have ha := wide hQ hz hl hu
    rw [hx,abs_zero] at ha
    linarith
  exact .inr ⟨hu,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ)
    (mul_neg_of_neg_of_pos (by linarith) hp)⟩

lemma traps (hQ : 64 ≤ Q) {γ : ℝ → Plane} {T : ℝ}
    (hd : Segment (σ • (ref 1).field) γ T) (hz : γ 0 = upperTurn 0 Q) :
    ∀ t ∈ Icc 0 T, γ t ∈ oval Q := by
  intro t ht
  have h₀ : q (γ 0) = Q := by rw [hz,q_upperTurn]
  simpa only [hz,E_turn,oval,mem_ofPred_eq] using conserved hd (by linarith) t ht

end Base
end CrossZero.Melnikov
