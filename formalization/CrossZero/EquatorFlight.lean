module

public import CrossZero.EquatorPath

@[expose] public section

/-! The compact angular passage solves the original quadratic system
after a strictly positive change of time and avoids the closed bottom. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}

lemma actual_arc (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) (hu : 0 < u)
    {w : ℝ → Plane} (ha : Arc (flow c) (domain c) (x,u) (start c x) w) :
    Above (x.1.actual c).field (upperTurn x.1.δ (top c x)) (read c x (w 1)) := by
  let a (t : ℝ) := u*x.2*(c*x.1.m)/speed c x (w t)
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < a t :=
    div_pos (mul_pos (mul_pos hu hs) (mul_pos hc hm)) (ha.mem _ ht).2.1
  have hca : ContinuousOn a (Icc 0 1) := by
    intro t ht
    have hf := (speed_c (r := 1) c ((x,u),w t) (ha.mem _ ht).1).continuousAt.comp
      (f := fun r => ((x,u),w r)) (continuousAt_const.prodMk (ha.ode _ ht).continuousAt)
    exact (continuousAt_const.div hf (ha.mem _ ht).2.1.ne').continuousWithinAt
  let γ (t : ℝ) := read c x (w t)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt γ (a t • (x.1.actual c).field.eval (γ t)) t :=
    (read_jet hc hm hs (ha.mem _ ht).1 (ha.mem _ ht).2.1 u).along (ha.ode _ ht)
  obtain ⟨R,hR,η,he,h0,h1,hη⟩ := Saddle.reclock hp hca hd
  refine ⟨R,hR,η,he,?_,h1,fun t ht => ?_⟩
  · rw [h0];unfold γ;rw [ha.start,start_eq hc hm hs]
  · obtain ⟨u,hu,hu'⟩ := hη t ht
    rw [hu'];unfold γ;rw [read,original_q]
    exact (one_lt_div (by positivity : 0 < (c*x.1.m)^2)).mpr ((lt_div_iff₀ hs).mpr (ha.mem _ hu).2.2)


def launch (c : ℝ) (y : Trial) : Local := (y,start c y.1)
def travel (c : ℝ) (y : Trial) := endMap (flow c) (domain c) (launch c y)

lemma travel_face (c : ℝ) (ha : -2 < a) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 < W a s u) :
    travel c ((ref a,s),u) = (u,W a s u) := by
  have he := (reference c ha hs hu hw).end_eq (flow_c (r := 1) c)
  simp only [travel,launch,he,path,mul_one]

lemma travel_tip (c : ℝ) (ha : -2 < a) (hu : 0 < u) :
    travel c (tip a,u) = (u,Real.exp (-I a 1 u)) := by
  rw [tip,travel_face c ha le_rfl hu (by rw [W_zero];exact Real.exp_pos _),W_zero]

lemma travel_zero (c : ℝ) (hd : Clear a 1 u) (hu : 0 < u) :
    travel c (tip a,u) = (u,Real.exp (-I a 1 u)) := by
  have he := (reference_of_clear c hd (s := 0) le_rfl hu
    (by rw [W_zero];exact Real.exp_pos _)).end_eq (flow_c (r := 1) c)
  simp only [travel,launch,tip,he,path,mul_one,W_zero]

theorem travel_of_clear (hc : 0 < c) (hd : Clear a 1 u) (hu : 0 < u) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (travel c) (tip a,u) ∧
      ∀ᶠ y : Trial in 𝓝 (tip a,u), 0 < y.1.1.m → 0 < y.1.2 →
        Above (y.1.1.actual c).field (upperTurn y.1.1.δ (top c y.1))
          (read c y.1 (travel c y)) := by
  have hh := reference_of_clear c hd (s := 0) le_rfl hu (by rw [W_zero];exact Real.exp_pos _)
  obtain ⟨hd,he⟩ := hh.local (n := n) (domain_open c) (flow_c c)
  have hl : ContDiffAt ℝ (n+1:ℕ) (launch c) (tip a,u) := by
    unfold launch start Settings.m Settings.δ
    fun_prop (disch := norm_num [tip])
  refine ⟨hd.comp _ (f := launch c) hl,?_⟩
  filter_upwards [hl.continuousAt.eventually he,
    continuousAt_snd.eventually (lt_mem_nhds hu)] with y hy hy' hm hs
  obtain ⟨w,hw,he⟩ := hy
  rw [travel,he]
  exact actual_arc hc hm hs hy' hw

theorem travel_c (hc : 0 < c) (ha : -2 < a) (hu : 0 < u) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (travel c) (tip a,u) ∧
      ∀ᶠ y : Trial in 𝓝 (tip a,u), 0 < y.1.1.m → 0 < y.1.2 →
        Above (y.1.1.actual c).field (upperTurn y.1.1.δ (top c y.1))
          (read c y.1 (travel c y)) :=
  travel_of_clear hc (clear ha hu.le) hu n

end CrossZero.UpperArc.Equator
