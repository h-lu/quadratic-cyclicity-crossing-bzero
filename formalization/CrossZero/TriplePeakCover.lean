module

public import CrossZero.TripleRateLimit

@[expose] public section

/-! For nearby coefficients the whole interval above a fixed
interior cut is covered by the same saddle chart. The exact zero
of the vertical velocity bounds every regular turn from above. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}
open Peak
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

lemma field_c (c : ℝ) : Continuous (UpperArc.field c) := by
  unfold UpperArc.field Settings.actual Settings.m Settings.k Settings.a Settings.b Settings.g
    Settings.δ
  fun_prop

lemma peak_upper (f : Shot w c v a J) (hm : 0 < (zoom z).1.m)
    (hs : StrictAntiOn (field c z).revG (Icc 0 (1/4)))
    (hh : 4 < atQ f z 0) (he : rest c (zoom z).1 (f.e.E (zoom z).1) = 0)
    (hr : (field c z).regular Q) : Q < atQ f z 0 := by
  have ht : atQ f z 0 = f.e.E (zoom z).1/(c*(zoom z).1.m)^2 := by
    change (f.e.E (zoom z).1-(0:ℝ)^J)/(c*(zoom z).1.m)^2 = _
    rw [zero_pow f.power.ne',_root_.sub_zero]
  have hd := sq_pos_of_pos (mul_pos f.exit.scale hm)
  have hp : 0 < f.e.E (zoom z).1 :=
    (div_pos_iff_of_pos_right hd).mp (ht ▸ (show 0 < atQ f z 0 by linarith))
  rw [rest_actual f.exit.scale hm hp,actual_zoom,← ht] at he
  have hz := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (div_pos hd hp).ne')
  exact lt_of_not_ge fun h => hz.not_lt (Params.high_negative hs hh.le h hr.2)

lemma peak_rising (f : Shot w c v a J) (hz : z.2.2 = 0)
    (hr : 0 < z.1) (hm : 0 < (zoom z).1.m)
    (hs : ∀ᶠ y in 𝓝 z, StrictAntiOn (field c y).revG (Icc 0 (1/4)) ∧
        rest c (zoom y).1 (f.e.E (zoom y).1) = 0)
    (hc : ContinuousAt f.e.E (zoom z).1)
    (hd : ∀ᶠ y in 𝓝 z, 0 < y.2.2 → (field c y).openTurn (f.top (zoom y)) →
      0 < deriv ((field c y).D 1) (f.top (zoom y))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 4 < atQ f z t → Rising (field c z) (atQ f z t) := by
  obtain ⟨l,hl,r,hr',hi⟩ := sample_near hz hd
  have hc' (s : ℝ) : ContinuousAt (fun y : Zoom => atQ f y s) z := by
    have hx := (zoom_c (s := 1)).continuous.continuousAt (x := z)
    change ContinuousAt (fun y : Zoom => (f.e.E (zoom y).1 - s^J)/(c*(zoom y).1.m)^2) z
    exact ((hc.comp (f := fun y => (zoom y).1) hx.fst).sub (continuousAt_const (y := s^J))).div
      (((continuousAt_const (y := c)).mul hx.fst.fst.fst).pow 2) (sq_pos_of_pos (mul_pos f.exit.scale hm)).ne'
  filter_upwards [Ioo_mem_nhdsGT hr'] with t ht hq
  have hlt : atQ f z r < atQ f z t :=
    div_lt_div_of_pos_right (sub_lt_sub_left (pow_lt_pow_left₀ ht.2 ht.1.le f.power.ne') (f.e.E (zoom z).1))
      (sq_pos_of_pos (mul_pos f.exit.scale hm))
  have h0 : 4 < atQ f z 0 := hq.trans_le
    (div_le_div_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ le_rfl ht.1.le J) (f.e.E (zoom z).1))
      (sq_nonneg (c*(zoom z).1.m)))
  apply rising_near f.exit.scale hr hm
  filter_upwards [hs,hi,(hc' r).eventually (gt_mem_nhds hlt),(hc' 0).eventually (lt_mem_nhds h0),
    ((zoom_c (s := 1)).continuous.continuousAt.fst.fst.fst.eventually
      (lt_mem_nhds hm))] with y ⟨ha,hb⟩ hy he h4 hm' T hT ho
  have h₁ := peak_upper f hm' ha h4 hb ho.1
  obtain ⟨u,hu,hu'⟩ := atQ_range f (z := y) hr'.le
    (show T ∈ Icc (atQ f y r) (atQ f y 0) from ⟨he.le.trans hT,h₁.le⟩)
  have hu0 : 0 < u := hu.1.lt_of_ne fun e => h₁.ne (hu'.symm.trans (by rw [e]))
  rw [← hu'] at ho ⊢
  exact hy u ⟨hl.le.trans hu.1,hu.2⟩ hu0 ho

end CrossZero.Realization
