module

public import CrossZero.EquatorCut

@[expose] public section

/-! Beyond a fixed angle, all of the remaining fast trajectory
lies in the domain of the horizontal projection, uniformly in the
large height. This identifies the label without a moving cut. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}

lemma valid_box (h : good b c a 0) :
    ∃ ε > 0, ∀ A r V : ℝ, |A-a| < ε → |r| < ε → |V| < ε →
      b.Valid (c,atFoot (ref A,r),V) := by
  have hf : ContinuousAt (fun z : ℝ × Plane => (c,atFoot (ref z.1,z.2.1),z.2.2))
      (a,0,0) := by
    have he : ContinuousAt atFoot (ref a,0) := (foot_c (r := 1) (by simp)).continuousAt
    exact continuousAt_const.prodMk ((he.comp (x := (a,(0:ℝ),(0:ℝ))) (g := atFoot) (f := fun z : ℝ × Plane => (ref z.1,z.2.1))
      (by unfold ref atLimit;fun_prop)).prodMk continuousAt_snd.snd)
  obtain ⟨ε,hε,hi⟩ := Metric.eventually_nhds_iff.mp (hf.eventually h)
  refine ⟨ε,hε,fun A r V h₁ h₂ h₃ => hi (y := (A,r,V)) ?_⟩
  simpa [Prod.dist_eq,Real.dist_eq] using And.intro h₁ (And.intro h₂ h₃)

lemma bounds {t R : ℝ} (ht : 0 < t) (ht' : 1 ≤ t) (hR : 0 ≤ R) :
    |ratio (cart 1 (t,R))| ≤ 1/t ∧ |verticalScale (cart 1 (t,R))| ≤ 2/t := by
  have hb : 0 < base 1 R := by simp [base];positivity
  have hl : 0 < t * base 1 R := mul_pos ht hb
  have hr : ratio (cart 1 (t,R)) = 1/(t*base 1 R) := by simp [ratio,cart]
  have he : ratio (cart 1 (t,R)) ≤ 1/t := by
    rw [hr]
    exact one_div_le_one_div_of_le ht (le_mul_of_one_le_right ht.le (by simp [base,hR]))
  have hp : 0 < ratio (cart 1 (t,R)) := hr.trans_gt (one_div_pos.mpr hl)
  have hy : R*ratio (cart 1 (t,R)) ≤ 1/t := by
    rw [hr,← mul_div_assoc,div_le_div_iff₀ hl ht,base]
    nlinarith
  refine ⟨(abs_of_pos hp).trans_le he,?_⟩
  have hi : 1+ratio (cart 1 (t,R)) ≤ 2 := by
    linarith [he.trans (one_div_le_one_div_of_le zero_lt_one ht')]
  change |R*ratio (cart 1 (t,R))*(1+ratio (cart 1 (t,R)))| ≤ 2/t
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul hy hi (by positivity) (by positivity)).trans_eq (by ring)

def ValidAfter (b : Chart K n) (c A u : ℝ) :=
  ∀ t ≥ u, ∀ R ≥ 0, b.Valid (encode c (ref A) (cart 1 (t,R)))

lemma after (h : good b c a 0) :
    ∃ L > 0, ∀ u > L, ∀ᶠ z : Plane in 𝓝 (a,u), ValidAfter b c z.1 z.2 := by
  obtain ⟨ε,hε,hi⟩ := valid_box h
  let L := max 1 (2/ε)
  refine ⟨L,zero_lt_one.trans_le (le_max_left ..),fun u hu => ?_⟩
  filter_upwards [continuousAt_fst.eventually (Metric.ball_mem_nhds _ hε),
    continuousAt_snd.eventually (lt_mem_nhds hu)] with z hz hu' t ht R hR
  have hh : L < t := lt_of_lt_of_le hu' ht
  have ht' := (le_max_left ..).trans hh.le
  have hp := zero_lt_one.trans_le ht'
  have he : 2/t < ε := (div_lt_iff₀ hp).mpr (by
    linarith [(div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hh)])
  have hb := bounds hp ht' hR
  exact hi z.1 _ _ (by simpa [Metric.mem_ball,Real.dist_eq] using hz)
    (hb.1.trans_lt ((div_lt_div_of_pos_right (by norm_num) hp).trans he)) (hb.2.trans_lt he)

lemma exact_face (ha : -2 < a) (hs : 0 < s) (hu : 0 < u) (hw : 0 < W a s u)
    (h : ValidAfter b c a u) :
    s*unit b c ((ref a,s),u) = foot a 1 (1/s) := by
  let y : Trial := ((ref a,s),u)
  have ht : Regular 1 (1/s) := ⟨by positivity,by unfold base;positivity⟩
  have he : travel c y = (u,W a s u) := travel_face _ ha hs.le hu hw
  have hy : xy s (travel c y) = trace a 1 (1/s) u := by
    rw [he,xy];simp only [W_height hs];rfl
  obtain ⟨_,hr,hv⟩ := decode (y := y) (c := c) hs (by rw [he];exact hu) (by rw [he];exact hw)
  rw [← show Section.label b c (ref a) (xy s (travel c y)) = s*unit b c y by
    change Section.label b c y.1.1 (xy y.1.2 (travel c y)) = y.1.2*unit b c y
    rw [Section.label,hr,hv,unit,mul_assoc],hy]
  have hi : u < root a 1 (E 1 (1/s)) := by
    by_contra! hn
    have hh := (clear ha hu.le).mono.monotoneOn ⟨(root_pos a 1 ht.E_pos).le,hn⟩
      (right_mem_Icc.mpr hu.le) hn
    rw [(root_spec _ _ ht.E_pos).2] at hh
    have hk : height a 1 (1/s) u ≤ 0 := (ht.level_anti.antitone hh).trans_eq ht.level_end
    rw [← W_height hs] at hk
    exact (div_pos hw hs).not_ge hk
  apply Section.exact_label ht ⟨hu,hi⟩
  intro t htu
  apply h t htu.1
  rcases htu.2.eq_or_lt with h'|h'
  · rw [h',ht.height_end]
  exact (ht.height_pos _ ⟨hu.le.trans htu.1,h'⟩).le

end CrossZero.UpperArc.Equator
