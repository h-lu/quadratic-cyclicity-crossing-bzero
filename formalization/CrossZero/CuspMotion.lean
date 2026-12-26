module

public import CrossZero.CuspCoercive

@[expose] public section

/-! Parameter derivatives in a chart with fixed time label. The relative
motion of the foot is harmless even for a vanishing linear factor. -/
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

@[simp] lemma slide_swap (x : Foot) (θ t : ℝ) :
    UpperArc.swap (slide x θ t) = slide (UpperArc.swap x) θ (-t) := by
  simp [UpperArc.swap,slide]

@[simp] lemma swap_twice (x : Foot) : UpperArc.swap (UpperArc.swap x) = x := by
  simp [UpperArc.swap]

lemma zoom_lim (h : Tendsto Z F (𝓝 (0,p,0))) (hd : p.δ = 0) :
    Tendsto (zoom ∘ Z) F (𝓝 (atLimit p.a p.k,0)) := by
  rw [← zoom_zero hd]
  exact ((zoom_c (s := 1)).continuous.tendsto _).comp h

lemma rev_lim (h : Tendsto Z F (𝓝 (0,p,0))) :
    Tendsto (revZ ∘ Z) F (𝓝 (0,p.flip,0)) :=
  ((revZ_c (s := 1)).continuous.tendsto _).comp h

lemma pos_rel (hd : p.δ = 0) (hz : Tendsto Z F (𝓝 (0,p,0))) (ht : Tendsto T F (𝓝 0))
    (hy : ContDiffAt ℝ 1 Y (atLimit p.a p.k,0)) (h₀ : 0 < Y (atLimit p.a p.k,0)) :
    Tendsto (fun i => rel Y (T i) (Z i)) F (𝓝 0) := by
  have hx := zoom_lim hz hd
  have hh := (partial_c hy).tendsto.comp (ht.prodMk_nhds hx)
  have h' := (hz.fst_nhds.mul hh).div (hy.continuousAt.tendsto.comp hx) h₀.ne'
  rw [zero_mul,zero_div] at h'
  exact h'

lemma linear_rel {V : Foot → ℝ} (hd : p.δ = 0) (hz : Tendsto Z F (𝓝 (0,p,0)))
    (ht : Tendsto T F (𝓝 0)) (hv : ContDiffAt ℝ 1 V (atLimit p.a p.k,0))
    (h₀ : 0 < V (atLimit p.a p.k,0)) (he : ∀ᶠ x in 𝓝 (atLimit p.a p.k,0), Y x = x.2*V x)
    (hp : ∀ᶠ i in F, 0 < (Z i).2.2) :
    Tendsto (fun i => rel Y (T i) (Z i)) F (𝓝 0) := by
  have hx := zoom_lim hz hd
  refine (pos_rel hd hz ht hv h₀).congr' ?_
  filter_upwards [hx.eventually (eventually_eventually_nhds.mpr he),
    hx.eventually (hv.eventually (by simp)),hp] with i hi hc hs
  let x := zoom (Z i)
  have h₁ : DifferentiableAt ℝ V x := hc.differentiableAt one_ne_zero
  have h₂ : DifferentiableAt ℝ Y x :=
    (differentiableAt_snd.mul h₁).congr_of_eventuallyEq hi
  have hi' : Tendsto (slide x (T i)) (𝓝 0) (𝓝 x) := by
    simpa only [slide_zero] using (slide_d x (T i)).continuousAt.tendsto
  have hh : paramD Y (T i) x = x.2*paramD V (T i) x :=
    (partial_law h₂ _).unique (((partial_law h₁ _).const_mul x.2).congr_of_eventuallyEq
      (hi'.eventually hi))
  change (Z i).1*paramD V (T i) x/V x = (Z i).1*paramD Y (T i) x/Y x
  rw [hh,show Y x = x.2*V x from hi.self_of_nhds,mul_left_comm (Z i).1 x.2,mul_div_mul_left _ _ (show x.2 ≠ 0 from hs.ne')]

def speedAt (W : Weight b (N+1)) (c v : ℝ) (Y : Foot → ℝ) (z : Zoom) :=
  W.reduced c (fixedV v) (withFoot Y z)

lemma foot_lim (hd : p.δ = 0) (hz : Tendsto Z F (𝓝 (0,p,0)))
    (hY : ContinuousAt Y (atLimit p.a p.k,0)) :
    Tendsto (withFoot Y ∘ Z) F (𝓝 (0,p,Y (atLimit p.a p.k,0))) :=
  hz.fst_nhds.prodMk_nhds (hz.snd_nhds.fst_nhds.prodMk_nhds
    (hY.tendsto.comp (zoom_lim hz hd)))

lemma speed_lim (h : Station W c v p.a p.k) (hd : p.δ = 0)
    (hz : Tendsto Z F (𝓝 (0,p,0))) (hY : ContinuousAt Y (atLimit p.a p.k,0))
    (hy : 0 ≤ Y (atLimit p.a p.k,0)) :
    Tendsto (speedAt W c v Y ∘ Z) F (𝓝 (leading (p,Y (atLimit p.a p.k,0)))) := by
  rw [← W.reduced_zero (Nat.succ_pos _) c (fixedV v)]
  have he := W.reduced_c (Nat.succ_pos _) hd h.exit h.norm hy (V := fixedV v) h.level
    contDiffAt_const
  exact he.continuousAt.tendsto.comp (foot_lim hd hz hY)

end CrossZero.Cusp
