module

public import CrossZero.CuspClosing

@[expose] public section

/-! A tangent killing the first component, and the exact relation
between its slope and the two parameter partial derivatives. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ} {Y R U : Foot → ℝ}

def verticalDir : Foot := (((0,0),(0,0),(0,1)),0)
def driftD (G : Foot → ℝ) (x : Foot) := fderiv ℝ G x verticalDir
def bend (G : Foot → ℝ) (x : Foot) := -(paramD G 0 x)/driftD G x

lemma direction_add (θ : ℝ) :
    ((direction θ,0) : Foot) = (direction 0,0) + θ • verticalDir := by
  simp [verticalDir,direction]

lemma partial_add (G : Foot → ℝ) (x : Foot) (θ : ℝ) :
    paramD G θ x = paramD G 0 x + θ*driftD G x := by
  rw [paramD,direction_add θ,map_add,map_smul]
  rfl

lemma bend_zero {G : Foot → ℝ} {x : Foot} (h : driftD G x ≠ 0) :
    paramD G (bend G x) x = 0 := by
  rw [partial_add,bend,div_mul_cancel₀ _ h,add_neg_cancel]

lemma driftD_c {G : Foot → ℝ} {x : Foot} (h : ContDiffAt ℝ 1 G x) :
    ContinuousAt (driftD G) x :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

lemma partial_cont {G : Foot → ℝ} {x : Foot} (h : ContDiffAt ℝ 1 G x) (θ : ℝ) :
    ContinuousAt (paramD G θ) x :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

namespace Joined
variable (h : Joined W c v a k Y R)
include h

lemma positive : 0 < driftD (closing W c v Y R) (atLimit a k,0) := by
  rw [driftD,h.derivative (d := verticalDir) rfl]
  change 0 < 1*floorSum b c (atLimit a k,0)
  simpa only [one_mul] using mul_pos zero_lt_one h.floors.2

lemma flat (θ : ℝ) : paramD (closing W c v Y R) θ (atLimit a k,0) =
    θ*floorSum b c (atLimit a k,0) := h.derivative (d := (direction θ,0)) rfl

lemma tangent : Tendsto (bend (closing W c v Y R)) (𝓝 (atLimit a k,0)) (𝓝 0) := by
  have ht := ((partial_cont h.smooth 0).neg.div (driftD_c h.smooth) h.positive.ne').tendsto
  simp only [Pi.div_apply,Pi.neg_apply,h.flat,zero_mul,neg_zero,zero_div] at ht
  exact ht

lemma regular : ∀ᶠ x in 𝓝 (atLimit a k,(0:ℝ)),
    0 < driftD (closing W c v Y R) x ∧ 0 < paramD (closing W c v Y R) 1 x ∧
      DifferentiableAt ℝ (closing W c v Y R) x := by
  have he : 0 < paramD (closing W c v Y R) 1 (atLimit a k,0) := by
    rw [h.flat,one_mul];exact h.floors.2
  filter_upwards [(driftD_c h.smooth).eventually (lt_mem_nhds h.positive),
    (partial_cont h.smooth 1).eventually (lt_mem_nhds he),h.smooth.eventually (by simp)]
    with x hx hy hz
  exact ⟨hx,hy,hz.differentiableAt one_ne_zero⟩

end Joined
end CrossZero.Cusp
