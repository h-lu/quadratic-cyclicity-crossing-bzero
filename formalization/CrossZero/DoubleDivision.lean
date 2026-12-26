module

public import CrossZero.DoubleFace
public import CrossZero.PoleAdjusted

@[expose] public section

/-! Stability of the slope after division along both centre axes.
A one-sided face identity suffices because the divided quantities
are smooth even at coinciding parameter values. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Center Defect Fiber
open Saddle (lastD lastD_eq lastD_smooth)
open Peak (atTime adjustTime)
variable {A G c e a m n σ t s y l r k : ℝ} {x : Data} {p : Settings} {z : Zoom}

def originD (s G A : ℝ) : Data := (origin 2 1 s G A,0)
def balance (R : Data → ℝ) (x : Pole.Input) := Pole.V R x / Pole.U R x
def compare (R : Data → ℝ) (x : Pole.Args) := balance R (Pole.sample x)

structure Shape (R : Data → ℝ) where
  m : ℝ
  n : ℝ
  negative : m < 0
  affine : Pole.Affine R 2 m n
  side : ℝ
  sign : side ≠ 0
  slope : ℝ → ℝ
  drop : ℝ
  dec : drop < 0
  deriv : HasDerivAt slope drop 0
  face : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ M N K : ℝ, slope (side*t) = N/M ∧
    ∀ G A, R (originD (side*t) G A) = K+G*N+A*M

namespace Shape
variable {R : Data → ℝ} (h : Shape R)

lemma on_face (G A : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), compare R (Pole.base 2 G A,h.side*t) = h.slope (h.side*t) := by
  filter_upwards [h.face] with t ht
  obtain ⟨M,N,K,he,hf⟩ := ht
  let s := h.side*t
  have hu : Pole.U R (originD s G A,0) = M := by
    simp only [Pole.U,Prod.fst_zero,zero_mul,add_zero]
    apply Pole.divide_affine (F := slice R) (p := ((basePt 1 s,2),G)) (n := K+G*N)
    exact hf G
  have hv : Pole.V R (originD s G A,0) = N := by
    simp only [Pole.V,Prod.snd_zero,zero_mul,add_zero]
    apply Pole.divide_affine (F := Pole.axisSlice R) (p := (basePt 1 s,2)) (n := K)
    intro u
    simpa only [zero_mul,add_zero] using! hf u 0
  change Pole.V R (originD s G A,0)/Pole.U R (originD s G A,0) = _
  rw [hu,hv,he]

include h
lemma regular (G A : ℝ) :
    ContDiffAt ℝ 5 (compare R) (Pole.start 2 G A) ∧
    Pole.U R (Pole.sample (Pole.start 2 G A)) < 0 := by
  obtain ⟨hu,hv,he,_⟩ := h.affine.uv G A
  have hp := he.trans_lt h.negative
  exact ⟨(hv.div hu hp.ne).comp _ (f := Pole.sample) Pole.sample_c.contDiffAt,hp⟩

lemma decreasing (G A : ℝ) :
    lastD (compare R) (Pole.start 2 G A) < 0 := by
  have hd := lastD_eq (n := 4) (h.regular G A).1
  let f (t : ℝ) := compare R (Pole.base 2 G A,t)
  have he : HasDerivAt f (lastD (compare R) (Pole.start 2 G A)) (h.side*0) := by
    rw [mul_zero];exact hd
  have hf := he.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul h.side)
  have hj : HasDerivAt h.slope h.drop (h.side*0) := by rw [mul_zero];exact h.deriv
  have hs := hj.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul h.side)
  have hi := Equator.right_deriv hf.differentiableAt hs (h.on_face G A)
  rw [hf.deriv,mul_one] at hi
  exact (mul_right_cancel₀ h.sign hi).trans_lt h.dec

lemma monotone (G A : ℝ) : ∀ᶠ y in 𝓝 (Pole.start 2 G A),
    _root_.deriv (fun t => compare R (y.1,t)) y.2 < 0 ∧
    (Pole.Small y.1 → Pole.rest R (Pole.sample y).1 = 0 →
      ∃ b < 0, R (Pole.sample y).1 = b*(y.1.1.1.2+y.1.1.1.1.2*compare R y)) := by
  obtain ⟨hc,hn⟩ := h.regular G A
  have hu := ((h.affine.uv G A).1.comp (Pole.start 2 G A)
    (f := Pole.sample) Pole.sample_c.contDiffAt).continuousAt
  filter_upwards [(lastD_smooth (n := 4) hc).continuousAt.eventually
    (gt_mem_nhds (h.decreasing G A)),hu.eventually (gt_mem_nhds hn)] with y hy hp
  change Pole.U R (Pole.sample y) < 0 at hp
  refine ⟨hy,fun he hz => ⟨_,hp,?_⟩⟩
  have hh : Pole.Small (Pole.sample y) := he
  change _ = Pole.U R (Pole.sample y) * _
  rw [Pole.parts R hh hz,compare,balance,mul_add,mul_left_comm (Pole.U R _) y.1.1.1.1.2,
    mul_div_cancel₀ _ hp.ne,mul_comm (Pole.U R _)]
  rfl

end Shape
end CrossZero.UpperArc.Double
