module

public import CrossZero.CornerLeftScale

@[expose] public section

/-! Uniform validity all the way down the left invariant line,
even when the starting scaled height diverges. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}

def Wide (b : Chart K (n+1)) (c : ℝ) (x : Bundle) :=
  ∀ R ∈ Icc 0 x.2.1, ∀ V ∈ Icc 0 x.2.2, b.Valid (c,atFoot (x.1,R),V)
def Valid (b : Chart K (n+1)) (c u : ℝ) :=
  ∀ᶠ x in 𝓝 (edge c u), b.Valid x

lemma wide (hv : Valid b c 0) : ∀ᶠ x in 𝓝 zeroX, Wide b c x := by
  have ht : ContinuousAt (fun x : Bundle => (c,atFoot (x.1,x.2.1),x.2.2)) zeroX :=
    continuousAt_const.prodMk (((foot_c (r := 1) (x := tip) (by simp)).continuousAt.comp (g := atFoot) (x := zeroX)
      (f := fun x : Bundle => (x.1,x.2.1)) (continuousAt_fst.prodMk continuousAt_snd.fst)).prodMk
        continuousAt_snd.snd)
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hv)
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,fun x hx R hR V hV => hh (y := (x.1,R,V)) ?_⟩
  simp only [zeroX,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at hx ⊢
  refine ⟨hx.1,?_,?_⟩ <;> constructor <;> linarith [hR.1,hR.2,hV.1,hV.2,hx.2.1.2,hx.2.2.2]

lemma label_eq (ho : Triangle c p τ β l) (hβ : β < 0) (hτ : τ ≤ 0)
    (hx : z.1 < 0) (hy : 0 ≤ z.2) (hz : barrier τ l z = 0)
    (hw : Wide b c (p,ratio z,verticalScale z)) :
    Section.label b c p z = l := by
  have hl := ho.sign
  have h₀ : 0 < base τ z.2 := by
    unfold base
    unfold barrier at hz
    linarith [mul_neg_of_pos_of_neg hl hx]
  have he := (barrier_zero hl).mp hz
  rw [he]
  refine Triangle.exact ho hy ?_
  intro t ht
  have hh : base τ z.2 ≤ base τ t :=
    add_le_add_right (mul_le_mul_of_nonpos_left ht.2 hτ) _
  have hb := h₀.trans_le hh
  have hn := line_left hl hb
  have hu := ratio_pos hn
  have hR : ratio (line τ l t) ≤ ratio z := by
    rw [he]
    have H (t : ℝ) : ratio (line τ l t) = l/base τ t := by
      simp [ratio,line,div_div_eq_mul_div]
    rw [H,H]
    exact div_le_div_of_nonneg_left hl.le h₀ hh
  have hr := ratio_pos hx
  have hV : verticalScale (line τ l t) ∈ Icc 0 (verticalScale z) := by
    unfold verticalScale
    have ht' := ht.1
    change t*ratio (line τ l t)*(1+ratio (line τ l t)) ∈ _
    exact ⟨by positivity,mul_le_mul (mul_le_mul ht.2 hR hu.le hy)
      (add_le_add_right hR _) (by positivity) (by positivity)⟩
  exact ⟨hb,hw _ ⟨hu.le,hR⟩ _ hV,sub_pos.mpr
    (hβ.trans (add_pos (Section.label_pos b c p hn) hl))⟩

end Left
end CrossZero.UpperArc.Corner
