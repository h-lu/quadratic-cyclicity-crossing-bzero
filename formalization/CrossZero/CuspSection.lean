module

public import CrossZero.CuspConnected

@[expose] public section

/-! Local analyticity of the unique selection. The two positive rows
join across k = 0 inside an open set. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

lemma positive_open (hx : ‖x‖ < 1/4) (h : Positive x) :
    ∀ᶠ y in 𝓝 x, Positive y := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hx
  have hB := abs_lt.mp hx.1
  have hk := abs_lt.mp hx.2.1
  have hi : 0 < 1+4*x.2.1 := by linarith
  have hs : 0 < Real.sqrt (1+4*x.2.1) := Real.sqrt_pos.mpr hi
  have hq : q₀ x.2.1 < 2 := (div_lt_iff₀ (by positivity : 0 < 1+Real.sqrt (1+4*x.2.1))).mpr
    (by linarith)
  have ht : ContinuousAt (fun y : Space => Bstar y.2.1) x := by
    have hc : ContinuousAt (fun y : Space => q₀ y.2.1) x := by
      unfold q₀
      fun_prop (disch := positivity)
    exact (continuousAt_const.sub hc).div (continuousAt_const.sub hc) (sub_pos.mpr hq).ne'
  have hf : ContinuousAt (fun y : Space => kInf y.1 y.2.2) x := by
    unfold kInf
    fun_prop (disch := apply mul_ne_zero <;> first | apply pow_ne_zero;linarith | linarith)
  have hb : ContinuousAt (fun y : Space => y.1) x := continuousAt_fst
  have hc : ContinuousAt (fun y : Space => y.2.1) x := continuousAt_snd.fst
  have ha : ContinuousAt (fun y : Space => y.2.2) x := continuousAt_snd.snd
  have hn := h.2
  unfold bound at hn
  split at hn
  next h' =>
    filter_upwards [ha.eventually (lt_mem_nhds h.1),hc.eventually (gt_mem_nhds h'.2.1),
      (hb.sub ht).eventually (lt_mem_nhds (sub_pos.mpr h'.2.2))] with y hy hk hg
    exact ⟨hy,by rw [bound,ite_eq_left ⟨hy.ne',hk,sub_pos.mp hg⟩]⟩
  split at hn
  next h' =>
    filter_upwards [ha.eventually (lt_mem_nhds h.1),hb.eventually (lt_mem_nhds h'.2.1),
      (hf.sub hc).eventually (lt_mem_nhds (sub_pos.mpr h'.2.2.2)),
      hc.eventually (lt_mem_nhds (show -(1:ℝ)/4 < x.2.1 by linarith))] with y hy hb' hg hu
    refine ⟨hy,?_⟩
    rcases lt_or_ge y.2.1 0 with ht'|ht'
    · rw [bound,ite_eq_left ⟨hy.ne',ht',(Bstar_neg (by linarith) ht').trans hb'⟩]
    rw [bound,ite_eq_right (fun v => v.2.1.not_ge ht'),
      ite_eq_left ⟨hy.ne',hb',ht',sub_pos.mp hg⟩]
  split_ifs at hn <;> contradiction

lemma Cutoffs.extend (c : Cutoffs ε M) (h : ∀ᶠ s in 𝓝[>] (0:ℝ), Unique ε M (anchor s)) :
    ∀ᶠ x in 𝓝 (0:Space), Positive x → Unique ε M x := by
  obtain ⟨a,ha,hu⟩ := Metric.mem_nhds_iff.mp c.interior
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min ha (by norm_num : (0:ℝ) < 1/4))
  have hi (x : Space) (hx : ‖x‖ < r) (hp : Positive x) : Interior ε M x :=
    hu (a := x) (by rw [mem_ball,dist_zero_right]; exact hx.trans (lt_min_iff.mp hr').1) hp
  obtain ⟨s,hs,h₀⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and h).exists
  filter_upwards [ball_mem_nhds (0:Space) hr] with x hx hp
  rw [mem_ball,dist_zero_right] at hx
  exact propagate (lt_min_iff.mp hr').2 hs (fun x hx hp =>
    (c.locally (hi x hx hp)).mono fun y hv hy hu => hv (hi y hy hu)) h₀
    (sector_iff.mpr ⟨hx,hp⟩)

lemma InRange.flip (h : InRange ε M x y) : InRange ε M (mirror x) (swap y) := by
  refine ⟨?_,h.2.1,Solves.flip h.2.2⟩
  simpa only [chosen,mirror,swap,Prod.norm_def,norm_neg] using h.1

lemma Unique.flip (h : Unique ε M x) : Unique ε M (mirror x) := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨swap y,hy.flip,fun v hv => ?_⟩
  have h' : swap v = y := he _ (by simpa only [mirror_mirror] using hv.flip)
  rw [← h',swap_swap]

def selection (ε M : ℝ) (x : Space) : Space := Classical.epsilon (InRange ε M x)

lemma Unique.chosen (h : Unique ε M x) : InRange ε M x (selection ε M x) :=
  Classical.epsilon_spec (ExistsUnique.exists h)

lemma mirror_bound (x : Space) :
    bound (mirror x).1 (mirror x).2.1 (mirror x).2.2 = bound x.1 x.2.1 x.2.2 :=
  Projection.rev_n (chosen x 0 0)

lemma mirror_near : Tendsto mirror (𝓝 0) (𝓝 0) := by
  simpa only [show mirror 0 = 0 by simp [mirror]] using
    (mirror_smooth (n := 1)).continuous.tendsto (0:Space)

lemma Cutoffs.both (c : Cutoffs ε M) (h : ∀ᶠ s in 𝓝[>] (0:ℝ), Unique ε M (anchor s)) :
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 → Unique ε M x := by
  have he := c.extend h
  filter_upwards [he,mirror_near.eventually he] with x hx hm hn
  have hn' : x.2.2 ≠ 0 := n_alpha (p := chosen x 0 0) hn
  rcases hn'.lt_or_gt with ha|ha
  · simpa only [mirror_mirror] using (hm ⟨neg_pos.mpr ha,(mirror_bound x).trans hn⟩).flip
  exact hx ⟨ha,hn⟩

end CrossZero.Cusp
