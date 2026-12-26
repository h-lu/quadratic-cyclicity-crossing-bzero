module

public import CrossZero.LogSlope

@[expose] public section

/-! The reciprocal formula is defined through entry data even at
a stop. J itself only has its intended interpretation on the open
domain of passage. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal.Weight
open Saddle
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c d y a k ε : ℝ} {p : Settings}
  {V : Foot → ℝ} (w : Weight b N)

def denominator (c : ℝ) (V : Foot → ℝ) (x : Foot) :=
  slopeDen (lastD (b.finish c) (w.target c V x))
    (lastD (lastD (b.finish c)) (w.target c V x)) (w.through c V x)
    (b.L c V x) (dot (b.L c V) x) (b.speedIn c x) (dot (b.speedIn c) x)

def reciprocal (c d : ℝ) (V : Foot → ℝ) (x : Foot) :=
  b.speedIn c x/d / w.denominator c V x

def J (c d : ℝ) (V : Foot → ℝ) (x : Foot) := -d*Real.log (dot (w.tail c V) x)

lemma denominator_base (hN : 0 < N) (c a k y : ℝ) (V : Foot → ℝ) :
    w.denominator c V (atLimit a k,y) = 1 := by
  simp [denominator,slopeDen,through,w.factor_zero hN (m_limit a k)]

lemma denominator_edge (hN : 0 < N) (c : ℝ) (p : Settings) (V : Foot → ℝ) :
    w.denominator c V (p,0) = 1 - c^2*p.g := by
  simp [denominator,slopeDen,through,w.factor_edge hN,b.L_edge]

lemma reciprocal_edge (hN : 0 < N) (c d : ℝ) (p : Settings) (V : Foot → ℝ) :
    w.reciprocal c d V (p,0) = (p.actual c).B / (d*(1-(p.actual c).B)) := by
  rw [reciprocal,w.denominator_edge hN,b.speed_edge,← div_mul_eq_div_div]
  rfl

structure Regular (c : ℝ) (V : Foot → ℝ) (x : Foot) : Prop where
  height : 0 < V x
  inlet : ContDiffAt ℝ (n+1:ℕ) V x
  outlet : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (w.target c V x)
  positive : 0 < lastD (b.finish c) (w.target c V x)
  law : 0 < b.L c V x

lemma regular (hN : 0 < N) (e : Exit b c p) (h : 0 < w.normValue c p)
    (hy : 0 ≤ y) (hv : 0 < V (p,y)) (hV : ContDiffAt ℝ (n+1:ℕ) V (p,y))
    (hl : 0 < b.L c V (p,y)) : ∀ᶠ x in 𝓝 (p,y), w.Regular c V x := by
  have hf : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (w.target c V (p,y)) := by
    rw [w.target_base hN e];exact e.finish_c
  have hd : 0 < lastD (b.finish c) (w.target c V (p,y)) := by
    rw [w.target_base hN e,e.derivative,e.mark_base]
    exact mul_pos e.unit_pos (central_factor_pos e.sign)
  have ht := (w.target_c h (by rw [e.plus];norm_num) hy hV).continuousAt
  filter_upwards [hV.continuousAt.eventually (lt_mem_nhds hv),hV.eventually (by simp),
    ht.eventually (hf.eventually (by simp)),
    ht.eventually ((lastD_smooth hf).continuousAt.eventually (lt_mem_nhds hd)),
    (b.L_c c hy hv hV).continuousAt.eventually (lt_mem_nhds hl)] with x h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

lemma regular_base (hN : 0 < N) (e : Exit b c (atLimit a k))
    (h : 0 < w.normValue c (atLimit a k)) (hy : 0 ≤ y)
    (hv : 0 < V (atLimit a k,y)) (hV : ContDiffAt ℝ (n+1:ℕ) V (atLimit a k,y)) :
    ∀ᶠ x in 𝓝 (atLimit a k,y), w.Regular c V x :=
  w.regular hN e h hy hv hV (by simp)

end CrossZero.Horizontal.Weight
