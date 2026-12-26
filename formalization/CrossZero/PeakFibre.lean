module

public import CrossZero.PeakInverse
public import CrossZero.FamilyLift

@[expose] public section

/-! Variation in time with the scaled field held fixed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}


abbrev Inside (F : Filter ι) := F ×ˢ 𝓝[>] (0:ℝ)

lemma inside_le : Inside F ≤ F ×ˢ 𝓝 (0:ℝ) := prod_mono le_rfl nhdsWithin_le_nhds
lemma inside_time : ∀ᶠ z in Inside F, 0 < z.2 :=
  tendsto_snd.eventually (eventually_mem_nhdsWithin)

def atTime (z : Zoom) (t : ℝ) : Zoom := (z.1,z.2.1,t)
def sampled (Z : ι → Zoom) (y : ι × ℝ) := atTime (Z y.1) y.2

def adjustTime (x : Data) (t : ℝ) : Data :=
  (((((x.1.1.1.1.1,t),x.1.1.1.2),x.1.1.2),x.1.2),x.2)

@[simp] lemma chartZ_time (c : ℝ) (x : Data) (t : ℝ) :
    chartZ c (adjustTime x t) = atTime (chartZ c x) t := rfl

@[simp] lemma time_origin (a G A : ℝ) :
    adjustTime (origin a (-1) 0 G A,0) 0 = (origin a (-1) 0 G A,0) := rfl

@[fun_prop] lemma adjustTime_c {n : ℕ∞ω} :
    ContDiff ℝ n (fun x : Data × ℝ => adjustTime x.1 x.2) := by unfold adjustTime;fun_prop

@[fun_prop] lemma atTime_c {n : ℕ∞ω} :
    ContDiff ℝ n (fun x : Zoom × ℝ => atTime x.1 x.2) := by unfold atTime;fun_prop

@[simp] lemma atTime_endpoint (f : Shot w c v a J) (z : Zoom) (t : ℝ) :
    f.endpoint (atTime z t) = f.endpoint z := rfl

lemma sampled_lim {z : Zoom} (ht : Tendsto Z F (𝓝 z)) :
    Tendsto (sampled Z) (Inside F) (𝓝 (atTime z 0)) :=
  ((atTime_c (n := 1)).continuous.tendsto (z,0)).comp
    (((ht.comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left inside_le)

lemma lift_time {P : Zoom → ℝ} {z : Zoom} (ht : Tendsto Z F (𝓝 z))
    (hc : ContDiffAt ℝ 2 P (atTime z 0)) :
    Lift F 2 (fun i t => P (atTime (Z i) t)) (P (atTime z 0)) :=
  Lift.mk ht (hc.comp (z,(0:ℝ)) (f := fun x : Zoom × ℝ => atTime x.1 x.2) atTime_c.contDiffAt)

lemma lift_axes {P : Data → ℝ} (ht : Tendsto X F (𝓝 (origin a (-1) 0 G A,0)))
    (hc : ContDiffAt ℝ 4 P (origin a (-1) 0 G A,0)) :
    Lift F 2 (fun i t => P (adjustTime (X i) t)) (P (origin a (-1) 0 G A,0)) :=
  Lift.mk ht ((hc.of_le (by norm_num : (2:ℕ∞ω) ≤ 4)).comp
    ((origin a (-1) 0 G A,(0:ℝ)),(0:ℝ)) (f := fun x : Data × ℝ => adjustTime x.1 x.2)
    adjustTime_c.contDiffAt)

def MixedControl (F : Filter ι) (Z : ι → Zoom)
    (f : Shot w c v a J) (g : Shot w c v (-a) J) :=
  ∃ e₁ e₂ : ι → ℝ → ℝ, (∃ l, Lift F 2 e₁ l) ∧ (∃ r, Lift F 2 e₂ r) ∧
    ∀ᶠ y in Inside F, mixed f g (sampled Z y) =
      (g.endpoint (revZ (Z y.1))-f.endpoint (Z y.1))*e₁ y.1 y.2 +
      (Z y.1).2.1.a * f.endpoint (Z y.1) * e₂ y.1 y.2

end CrossZero.UpperArc.Peak
