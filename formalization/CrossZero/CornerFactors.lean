module

public import CrossZero.CornerSolve

@[expose] public section

/-! Smooth factors of any affine face function in the right
endpoint and the signed quadratic defect, on a fixed radial scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}

abbrev Signal := Mix × Data
def ref (G A : ℝ) : Signal := (unitMix,seed G A)

def coeffR (R : Data → ℝ) (q : Signal) :=
  q.1.2.2.1*(lin R q.2 + q.1.1*divide R q.2)
def coeffG (R : Data → ℝ) (q : Signal) :=
  quad R q.2 + q.1.2.1*divide R q.2 - q.1.2.2.2*(lin R q.2 + q.1.1*divide R q.2)

variable {m : Mix} {R : Data → ℝ} {j k : ℝ} {q : Signal}
lemma Solves.split {h : Pair W c v} (s : h.Solves y m) (hr : rest R y = 0) :
    R y = h.R₀ y*coeffR R (m,y) + y.1.1.2*coeffG R (m,y) := by
  conv_lhs => rw [split_axes R y,hr,s.1,s.2.1]
  simp only [coeffR,coeffG]
  ring

namespace Affine
variable (r : Affine R j k)
include r

lemma valueR (G A : ℝ) : coeffR R (ref G A) = j := by
  simp [ref,unitMix,coeffR,r.lin0]
lemma valueG (G A : ℝ) : coeffG R (ref G A) = k-j := by
  simp [ref,unitMix,coeffG,r.lin0,r.quad0]

lemma factor_c (G A : ℝ) :
    ContDiffAt ℝ 5 (coeffR R) (ref G A) ∧ ContDiffAt ℝ 5 (coeffG R) (ref G A) := by
  obtain ⟨ha,hg,hd⟩ := r.smooth G A
  have hl := ha.comp (ref G A) (f := @Prod.snd Mix Data) contDiffAt_snd
  have hq := hg.comp (ref G A) (f := @Prod.snd Mix Data) contDiffAt_snd
  have ht := hd.comp (ref G A) (f := @Prod.snd Mix Data) contDiffAt_snd
  have hu := hl.add (contDiffAt_fst.fst.mul ht)
  exact ⟨contDiffAt_fst.snd.snd.fst.mul hu,(hq.add (contDiffAt_fst.snd.fst.mul ht)).sub
    (contDiffAt_fst.snd.snd.snd.mul hu)⟩

end Affine

def reparam (q : Signal) : Signal := (q.1,h.change q.2)
def H₂ (q : Signal) := coeffR h.H₀ (h.reparam q)
def J (q : Signal) := coeffG h.H₀ (h.reparam q)

@[simp] lemma reparam0 (G A : ℝ) : h.reparam (ref G A) = ref G A :=
  Prod.ext rfl (h.change0 G A)
@[simp] lemma H₂0 (G A : ℝ) : h.H₂ (ref G A) = 0 := by
  rw [H₂,h.reparam0,h.H_affine.valueR]
@[simp] lemma J0 (G A : ℝ) : h.J (ref G A) = h.U tip := by
  rw [J,h.reparam0,h.H_affine.valueG,_root_.sub_zero]

lemma reparam_c (G A : ℝ) : ContDiffAt ℝ 5 h.reparam (ref G A) :=
  by
    have ht : ContDiffAt ℝ 5 h.change (seed G A) := (h.change_c G A).of_le (by norm_num)
    have hh := ht.comp (ref G A) (f := @Prod.snd Mix Data) contDiffAt_snd
    exact contDiffAt_fst.prodMk hh

lemma H₂_c (G A : ℝ) : ContDiffAt ℝ 5 h.H₂ (ref G A) := by
  have hh := (h.H_affine.factor_c G A).1
  rw [← h.reparam0] at hh
  exact hh.comp _ (h.reparam_c G A)
lemma J_c (G A : ℝ) : ContDiffAt ℝ 5 h.J (ref G A) := by
  have hh := (h.H_affine.factor_c G A).2
  rw [← h.reparam0] at hh
  exact hh.comp _ (h.reparam_c G A)

lemma split_H (G A : ℝ) : ∀ᶠ y in 𝓝 (seed G A), ∀ m, h.Solves y m → h.allowed (chartZ c y) →
    h.H₁ (chartZ c y) = h.R₀ y*h.H₂ (m,y)+y.1.1.2*h.J (m,y) := by
  filter_upwards [h.H_rest G A] with y hh m hs hu
  obtain ⟨hr,he⟩ := hh hu
  rw [← he]
  have hq : h.Solves (h.change y) m := hs.time (h.e.direct (zoom (chartZ c y))).2
  exact hq.split hr

end Pair
end CrossZero.UpperArc.Corner
