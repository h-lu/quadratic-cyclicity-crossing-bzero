module

public import CrossZero.PeakFlight

@[expose] public section

/-! Entry distances of a true turn to the two separatrices.
One common integer may be chosen for both reflected passages. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {a c : ℝ} {e : Cap c a} {J : ℕ}

def turnData (J : ℕ) (x : Family) : Node := (x.1,x.2^J,0)
def turnY (J : ℕ) (x : Family) : Family := (x.1,x.2^J)

@[fun_prop] lemma turnData_c {n : ℕ∞ω} (J : ℕ) : ContDiff ℝ n (turnData J) := by
  unfold turnData;fun_prop
@[fun_prop] lemma turnY_c {n : ℕ∞ω} (J : ℕ) : ContDiff ℝ n (turnY J) := by
  unfold turnY;fun_prop

lemma turnY_t (a : ℝ) (h : 0 < J) : Tendsto (turnY J) (𝓝 (ref a,0)) (𝓝 (ref a,0)) := by
  simpa [turnY,h.ne'] using (turnY_c (n := 1) J).continuous.tendsto (ref a,0)

lemma turnData_t (a : ℝ) (h : 0 < J) : Tendsto (turnData J) (𝓝 (ref a,0)) (𝓝 (tip a)) := by
  simpa [turnData,tip,h.ne'] using (turnData_c (n := 1) J).continuous.tendsto (ref a,0)

lemma root_pow (hj : 0 < J) {x : ℝ} (hx : 0 < x) :
    (x^((J:ℝ)⁻¹))^J = x := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]

namespace Frame
variable (u : Frame e)

structure Entry (J : ℕ) where
  R : Family → ℝ
  W : Family → ℝ
  rc : ContDiffAt ℝ 15 R (ref a,0)
  wc : ContDiffAt ℝ 15 W (ref a,0)
  rp : 0 < R (ref a,0)
  wp : 0 < W (ref a,0)
  spec : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)),
    u.rect (turnData J x) = (x.1,(x.2*R x)^J,x.2^J*W x)

lemma entry (hj : 0 < J) : Nonempty (u.Entry J) := by
  obtain ⟨f,hf,he,hu⟩ := u.right.unit
  obtain ⟨g,hg,hg',hv⟩ := u.left.unit
  have h₁ : turnY J (ref a,0) = (ref a,0) := by simp [turnY,hj.ne']
  have h₂ : 0 < -g (turnY J (ref a,0)) := by rw [h₁,hg',neg_neg];exact pos_pos _
  have hc : ContDiffAt ℝ 15 (fun x => -g (turnY J x)) (ref a,0) := by
    rw [← h₁] at hg
    exact (hg.comp _ (f := turnY J) (turnY_c J).contDiffAt).neg
  let R (x : Family) := (-g (turnY J x))^((J:ℝ)⁻¹)
  refine ⟨⟨R,f ∘ turnY J,hc.rpow contDiffAt_const h₂.ne',?_,rpow_pos_of_pos h₂ _,?_,?_⟩⟩
  · rw [← h₁] at hf
    exact hf.comp _ (turnY_c J).contDiffAt
  · rw [Function.comp_apply,h₁,he];exact pos_pos a
  filter_upwards [(turnY_t a hj).eventually hu,(turnY_t a hj).eventually hv,
    hc.continuousAt.eventually (lt_mem_nhds h₂)] with x h h' hp
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change 0-u.g (turnY J x) = _
    rw [h',mul_pow,show R x^J = -g (turnY J x) from root_pow hj hp]
    simp [turnY]
  change u.f (turnY J x)-0 = _
  rw [h,_root_.sub_zero];rfl

namespace Entry
variable {u} (v : u.Entry J)
def data (x : Family) : Node := (x.1,x.2*v.R x,x.2^J*v.W x)
lemma data_c : ContDiffAt ℝ 15 v.data (ref a,0) :=
  contDiffAt_fst.prodMk ((contDiffAt_snd.mul v.rc).prodMk ((contDiffAt_snd.pow J).mul v.wc))
lemma data0 (hj : 0 < J) : v.data (ref a,0) = tip a := by simp [data,tip,hj.ne']
lemma data_t (hj : 0 < J) : Tendsto v.data (𝓝 (ref a,0)) (𝓝 (tip a)) := by
  rw [← v.data0 hj];exact v.data_c.continuousAt

end Entry
end Frame
end CrossZero.UpperArc.Peak
