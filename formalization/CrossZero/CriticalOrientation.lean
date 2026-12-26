module

public import CrossZero.LawVariation
public import CrossZero.LogBalance

@[expose] public section

/-! At any critical zero in the full physical interval the sign of
the derivative is forced by b, provided there is an actual closing
orbit in the neighborhood and the field is not reversible. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.Saddle.Law
open Power.Negative

variable {d : ℝ} (l : Law d)
variable {ι : Type} {L : Filter ι} [L.NeBot]
  {p : ι → Params} {X Q : ι → ℝ} {w : Axis}

include l in
lemma drift_zero_lim (hp : Tendsto p L (𝓝 (ref d))) (hX : Tendsto X L (𝓝 (top d)))
    (hw : Tendsto (fun i => dir (p i)) L (𝓝 w)) (ha : ∀ i, asym (p i) ≠ 0)
    (hc : ∀ i, Closes (p i) (X i)) (hf : ∀ i, (p i).f (X i) = 0) :
    w.2.2 = 0 := by
  have ht := diff_lim₂ l.floorC (by norm_num) hp hX hw ha
  rw [l.var_floor] at ht
  have h : 2*(w.2.2 * deltaD l.B d) = 0 := by
    apply tendsto_nhds_unique ht
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [(hp.prodMk_nhds hX).eventually l.f_eq] with i hi
    rw [← hi (hc i),hf,zero_div]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_right l.drift_pos.ne'

set_option maxHeartbeats 800000 in
lemma critical_lim (hp : Tendsto p L (𝓝 (ref d))) (hQ : Tendsto Q L (𝓝 (top d)))
    (hw : Tendsto (fun i => dir (p i)) L (𝓝 w)) (ha : ∀ i, asym (p i) ≠ 0)
    (had : ∀ i, l.admissible (p i) (Q i)) (hz : ∀ i, (p i).D 1 (Q i) = 0)
    (hs : ∀ i, 0 ≤ (p i).b * deriv ((p i).D 1) (Q i)) :
    variation l.E d w = 0 ∧ 0 ≤ w.2.1 * (2 * variation l.expM d w) := by
  let u (i : ι) := l.gap (p i,Q i)
  let v (i : ι) := l.gap (rev (p i),Q i)
  let j (i : ι) := l.J (p i,Q i) - l.J (rev (p i),Q i)
  let j' (i : ι) := lastD l.J (p i,Q i) - lastD l.J (rev (p i),Q i)
  have hp' := (rev_tends d).comp hp
  have ht : Tendsto l.gap (𝓝 (tip d)) (𝓝 0) := by rw [← l.gap0]; exact l.gapC.continuousAt
  have hu : Tendsto u L (𝓝 0) := ht.comp (hp.prodMk_nhds hQ)
  have hv : Tendsto v L (𝓝 0) := ht.comp (hp'.prodMk_nhds hQ)
  have hY : Tendsto (fun i => (u i-v i)/size (p i)) L (𝓝 (2*variation l.E d w)) := by
    apply (diff_lim l.Ec (by norm_num) hp hw ha).congr'
    filter_upwards with i
    simp only [u,v,gap,sub_sub_sub_cancel_right]
  have hN := diff_lim l.gC (by norm_num) hp hw ha
  have hK := diff_lim₂ l.JC (by norm_num) hp hQ hw ha
  have hK' := diff_lim₂ (lastD_smooth (n := 2) l.JC) (by norm_num) hp hQ hw ha
  have hβ : Tendsto (fun i => (dir (p i)).2.1) L (𝓝 w.2.1) := hw.snd_nhds.fst_nhds
  have h := balance_limit (a := fun i => l.expM (p i)) (b := fun i => l.expM (rev (p i)))
    (r := fun i => size (p i)) (j := j) (j' := j') hu hv
    (fun i => sub_pos.mpr (had i).1) (fun i => sub_pos.mpr (had i).2)
    (l.gC.continuousAt.tendsto.comp hp) (l.gC.continuousAt.tendsto.comp hp') l.g_pos
    (fun i => size_pos (ha i)) hY hN hK hK' hβ
  suffices 2 * variation l.E d w = 0 ∧ 0 ≤ w.2.1 * (2 * variation l.expM d w) from
    ⟨(mul_eq_zero.mp this.1).resolve_left two_ne_zero,this.2⟩
  apply h
  · filter_upwards [(hp.prodMk_nhds hQ).eventually l.D_eq] with i hi
    have h0 := (hi (had i)).symm.trans (hz i)
    dsimp only [logSlope] at h0
    dsimp only [u,v,gap,j]
    linarith
  filter_upwards [(hp.prodMk_nhds hQ).eventually l.D_deriv] with i hi
  have h0 := hs i
  rw [b_dir (ha i),mul_assoc,(hi (had i)).deriv] at h0
  exact nonneg_of_mul_nonneg_right h0 (size_pos (ha i))

lemma impossible (hw : ‖w‖ = 1) (hδ : w.2.2 = 0) (hE : variation l.E d w = 0)
    (hs : 0 ≤ w.2.1 * (2 * variation l.expM d w)) : False := by
  have hb : w.2.1 = 0 := by
    by_contra hn
    rw [l.var_n hδ,show w.2.1 * (2 * (-(w.2.1 * rad d) / (d*rad d)^2)) =
        -(2*w.2.1^2*rad d/(d*rad d)^2) by ring] at hs
    have hd := l.small_d.1
    have hr := rad_pos l.small_d
    exact (not_lt_of_ge hs) (neg_neg_of_pos (by positivity))
  rw [l.var_E hb hδ] at hE
  have hα := (mul_eq_zero.mp hE).resolve_right l.alpha_neg.ne
  have hh : w = 0 := Prod.ext hα (Prod.ext hb hδ)
  simp [hh] at hw

theorem orientation :
    ∀ᶠ z in 𝓝 (ref d,top d,top d),
      asym z.1 ≠ 0 → Closes z.1 z.2.1 → z.1.f z.2.1 = 0 →
      l.admissible z.1 z.2.2 → z.1.D 1 z.2.2 = 0 →
      z.1.b * deriv (z.1.D 1) z.2.2 < 0 := by
  by_contra h
  rw [not_eventually] at h
  push Not at h
  obtain ⟨s,ht,hs⟩ := exists_seq_forall_of_frequently h
  have hw (i) : dir (s i).1 ∈ Metric.sphere (0:Axis) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,dir_norm (hs i).1]
  obtain ⟨w,hw',φ,hφ,hlim⟩ := (isCompact_sphere (0:Axis) 1).tendsto_subseq hw
  rw [Metric.mem_sphere,dist_zero_right] at hw'
  have ht' := ht.comp hφ.tendsto_atTop
  have ha (i) := (hs (φ i)).1
  have hδ := l.drift_zero_lim ht'.fst_nhds ht'.snd_nhds.fst_nhds hlim ha
    (fun i => (hs (φ i)).2.1) (fun i => (hs (φ i)).2.2.1)
  have he := l.critical_lim ht'.fst_nhds ht'.snd_nhds.snd_nhds hlim ha
    (fun i => (hs (φ i)).2.2.2.1) (fun i => (hs (φ i)).2.2.2.2.1)
    (fun i => (hs (φ i)).2.2.2.2.2)
  exact l.impossible hw' hδ he.1 he.2

end CrossZero.Saddle.Law
