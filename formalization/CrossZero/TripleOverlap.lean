module

public import CrossZero.TripleDecrease

@[expose] public section

/-! The two open conditions overlap along the drift interval.
The positive value in the overlap has to precede the negative
one by strict monotonicity on the certified final interval. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

variable {x y : ℝ}

theorem positive_open (R : ℝ) : IsOpen (Positive R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨x,hx,ho,hf⟩
  have ht : Tendsto (fun q => (q,x)) (𝓝 p) (𝓝 (p,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually ho.eventually_joint,
    ht.eventually (ho.f_joint_smooth.continuousAt.eventually (lt_mem_nhds hf))] with q hq hv
  exact ⟨x,hx,hq,hv⟩

theorem negative_open (R : ℝ) : IsOpen (Negative R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨x,hx,ho,hf,hd,hr⟩
  have ht : Tendsto (fun q => (q,x)) (𝓝 p) (𝓝 (p,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually ho.eventually_joint,
    ht.eventually (ho.f_joint_smooth.continuousAt.eventually (gt_mem_nhds hf)),
    ht.eventually (ho.f_partial_cont.eventually (gt_mem_nhds hd)),
    eventually_eventually_nhds.mpr hr] with q hq hv ha hh
  exact ⟨x,hx,hq,hv,ha,hh⟩

lemma High.continuous (h : High p M) (hx : M ≤ x) (hy : p.regular y) :
    ContinuousOn p.f (Icc x y) :=
  fun _ ht => (h.span hx hy _ ht).f_smooth.continuousAt.continuousWithinAt

lemma High.cross (h : High p M) (hx : M ≤ x) (hy : p.regular y)
    (he : x ≤ y) (hf : p.f x * p.f y < 0) :
    ∃ t ∈ Ioo x y, p.root t := by
  have hv : 0 ∈ p.f '' (Ioo x y) := by
    rcases mul_neg_iff.mp hf with hh|hh
    · exact intermediate_value_Ioo' he (h.continuous hx hy) ⟨hh.2,hh.1⟩
    exact intermediate_value_Ioo he (h.continuous hx hy) hh
  obtain ⟨t,ht,hf'⟩ := hv
  have ho := h.span hx hy t (Ioo_subset_Icc_self ht)
  exact ⟨t,ht,ho.1,ho.passes,hf'⟩

lemma High.exclude (h : High p M) (hR : M ≤ R)
    (hr : p.f R < 0) (hn : ∀ x ≥ R, ¬p.root x) : p ∉ Positive R := by
  rintro ⟨q,hq,ho,hf⟩
  obtain ⟨t,ht,he⟩ := h.cross hR ho.1 hq (mul_neg_of_neg_of_pos hr hf)
  exact hn t ht.1.le he

def OuterSigns (p : Params) (R : ℝ) :=
  ∃ x ≥ R, ∃ y > x, p.openTurn x ∧ p.openTurn y ∧ 0 < p.f x ∧ p.f y < 0

lemma overlap (h : High p M) (hR : M ≤ R) (hh : p ∈ Positive R ∩ Negative R) :
    OuterSigns p R := by
  obtain ⟨⟨x,hx,ho,hf⟩,⟨y,hy,ho',hf',hd,hr⟩⟩ := hh
  refine ⟨x,hx,y,?_,ho,ho',hf,hf'⟩
  by_contra! he
  have hm := (hr.falling h (hR.trans hy) ((falling_iff ho').mp hd) ho.1).1.antitoneOn
  exact hf.not_ge ((hm (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) he).trans hf'.le)

theorem choose_outer {Y : ℝ → Params} (hc : Continuous Y)
    (hR : M ≤ R) (hd : 0 < d)
    (hh : ∀ t ∈ Icc (-d) d, High (Y t) M ∧ Late (Y t) R)
    (h₁ : (Y (-d)).f R < 0) (hn : ∀ x ≥ R, ¬(Y (-d)).root x)
    (h₂ : 0 < (Y d).f R) (ho : (Y d).openTurn R) :
    ∃ t ∈ Icc (-d) d, OuterSigns (Y t) R := by
  have he : -d ≤ d := (neg_nonpos.mpr hd.le).trans hd.le
  have hs (t) (ht : t ∈ Icc (-d) d) := alternatives (hh t ht).1 hR (hh t ht).2
  have h' := left_mem_Icc.mpr he
  have hl : Y (-d) ∈ Negative R :=
    (hs _ h').resolve_left ((hh _ h').1.exclude hR h₁ hn)
  obtain ⟨t,ht,hp⟩ := isPreconnected_Icc (a := -d) (b := d)
    (Y ⁻¹' Positive R) (Y ⁻¹' Negative R) ((positive_open R).preimage hc)
    ((negative_open R).preimage hc) (fun _ h => hs _ h)
    ⟨d,right_mem_Icc.mpr he,R,le_rfl,ho,h₂⟩ ⟨-d,h',hl⟩
  exact ⟨t,ht,overlap (hh _ ht).1 hR hp⟩

end CrossZero.Realization
