module

public import CrossZero.PeakLinear

@[expose] public section

/-! In the odd endpoint combination R-L the coefficient of G
has an extra factor a. Its quotient tends to zero. -/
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

variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

def endDiff (f : Shot w c v a J) (g : Shot w c v (-a) J) (x : Data) := g.endR x - f.endL x
def endOdd (f : Shot w c v a J) (x : Data) := x.1.1.1.2 * f.endL x

lemma endDiff_vanish (h : Match f g) (G A : ℝ) :
    Vanishes (slice (endDiff f g)) (origin a (-1) 0 G A) := by
  have hh : ∀ᶠ x in 𝓝 (origin a (-1) 0 G A), x.1.1.2 = 0 → a = 0 := by
    by_cases ha : a = 0
    · exact Eventually.of_forall fun _ _ => ha
    have ht : ContinuousAt (fun x : Axes => x.1.1.2) (origin a (-1) 0 G A) := by fun_prop
    filter_upwards [ht.eventually_ne ha] with x hx he
    exact (hx he).elim
  filter_upwards [hh,continuousAt_fst.fst.eventually f.onAxisL,
    continuousAt_fst.fst.eventually g.onAxisR] with x ha h₁ h₂ hr hA hc
  rcases x with ⟨⟨⟨y,r⟩,s⟩,t⟩
  change t = 0 at hA
  subst t
  change r*s = 0 at hc
  change g.endR ((((y,r),s),0),0) - f.endL ((((y,r),s),0),0) = 0
  apply sub_eq_zero.mpr
  rcases mul_eq_zero.mp hc with he|he
  · subst r
    exact (h.equal (ha rfl) (reflected_axis c y s)).2.2.2
  · subst s
    exact (h₂ hr).trans (h₁ hr).symm

lemma endDiff_form (h : Match f g) (G A : ℝ) :
    FormAt (endDiff f g) (fun x => g.lineR x+f.lineL x) (fun _ => 0)
      (origin a (-1) 0 G A) := by
  refine ⟨((g.endR_c G A).sub (f.endL_c G A)).of_le (by norm_num),endDiff_vanish h G A,?_⟩
  filter_upwards [g.endR_face G A,f.endL_face G A] with x hx hy
  rw [slice,endDiff,hx,hy]
  ring

theorem endDiff_coeffs (h : Match f g) (G A : ℝ) :
    Coeffs (endDiff f g) (origin a (-1) 0 G A) (pos a + pos (-a)) 0 := by
  simpa only [Shot.lineR0,Shot.lineL0] using (endDiff_form h G A).expand
    (endDiff_form h 0 0) ((g.lineR_c G A).add (f.lineL_c G A)) continuousAt_const

theorem endOdd_coeffs (f : Shot w c v a J) (G A : ℝ) :
    Coeffs (endOdd f) (origin a (-1) 0 G A) (-(a*pos (-a))) 1 := by
  obtain ⟨P,Q,H,hP,hQ,hH,hp,hq,he⟩ := f.directL G A
  have ha : ContinuousAt (fun x : Data => x.1.1.1.2) (origin a (-1) 0 G A,0) := by fun_prop
  refine ⟨fun x => x.1.1.1.2*P x,Q,fun x => x.1.1.1.2*H x,ha.mul hP,hQ,ha.mul hH,
    by dsimp only;rw [hp,mul_neg];rfl,hq,?_⟩
  filter_upwards [he] with x hx hr
  rw [endOdd,hx hr,coef]
  ring

end CrossZero.UpperArc.Peak
