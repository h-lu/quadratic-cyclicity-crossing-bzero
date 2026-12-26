module

public import CrossZero.PeakBracket
public import CrossZero.PatternCount

@[expose] public section

/-! Apply the shape theorem on the full interval ending at an
actual turn. The lower cut need not be a zero or a periodic orbit. -/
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

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {t u ε β : ℝ}

lemma atQ_anti (f : Shot w c v a J) (hu : 0 < u) (hut : u ≤ t) : atQ f z t ≤ atQ f z u := by
  exact div_le_div_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hu.le hut J) _)
    (sq_nonneg _)

lemma atQ_range (f : Shot w c v a J) (hut : u ≤ t) {Q : ℝ}
    (hQ : Q ∈ Icc (atQ f z t) (atQ f z u)) : ∃ r ∈ Icc u t, atQ f z r = Q := by
  have hc : Continuous (atQ f z) := by
    change Continuous (fun r : ℝ => (f.e.E (zoom z).1-r^J)/(c*(zoom z).1.m)^2)
    fun_prop
  exact intermediate_value_Icc' hut hc.continuousOn hQ

lemma Region.span (hut : u ≤ t) (h : ∀ r ∈ Icc u t, Region f g z r)
    (ho : (field c z).passes (atQ f z u)) :
    ∀ Q ∈ Icc (atQ f z t) (atQ f z u), (field c z).openTurn Q := by
  intro Q hQ
  obtain ⟨r,hr,rfl⟩ := atQ_range f hut hQ
  exact Region.bracket hr.1 (fun _ hh => h _ (Icc_subset_Icc le_rfl hr.2 hh)) ho

lemma Polar.rescale {L R σ : ℝ} (h : Polar β L R) (hs : 0 < σ) :
    Polar β L (σ*R) :=
  ⟨fun hl hr => h.1 hl (nonneg_of_mul_nonneg_right hr hs),
    fun hl hr => h.2 hl (nonpos_of_mul_nonpos_right hr hs)⟩

theorem build_span {H T : ℝ → ℝ} (hz : 0 < z.1) (hut : u ≤ t)
    (h : ∀ r ∈ Icc u t, Region f g z r)
    (hs : ∀ r ∈ Icc u t, ShapeAt f g z H T r)
    (ho : (field c z).passes (atQ f z u))
    (hp : Polar β (f.endpoint z) (g.endpoint (revZ z)))
    (hcut : Prefix ((field c z).D 1) β (atQ f z t)) :
    OnSpan ((field c z).D 1) (H ∘ paramQ f z) (T ∘ paramQ f z)
      (f.endpoint z) (scaleD c z*g.endpoint (revZ z)) β (atQ f z t) (atQ f z u) := by
  have he := Region.span hut h ho
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hz) _
  refine ⟨?_,fun Q hQ => ((he Q hQ).D_smooth 1).here.differentiableAt (by simp),
    hp.rescale hd,hcut⟩
  intro Q hQ
  obtain ⟨r,hr,hr'⟩ := atQ_range f hut hQ
  have hh := (h r hr).actual.mp ((hr'.symm ▸ he Q hQ : (field c z).openTurn (atQ f z r)).passes)
  rw [← hr']
  exact (hs _ hr).pattern hh hz (h r hr).smooth

def Classified (D : ℝ → ℝ) (β b x : ℝ) :=
  CriticalLast D β b x ∧ (β ≤ 0 → β*deriv D x < 0)

theorem Ratios.span_full [NeBot F] (s : Ratios F Z ρ p j r)
    (h : Match i₀ i₁) (hj : 0 < j) (hm : ScaledMixed F Z ρ i₀ i₁) :
    ∃ ε > 0, ∀ᶠ i in F, 0 < (Z i).1 → 0 < (zoom (Z i)).1.m →
      ∀ t ∈ Ioo 0 ε, ∀ u ∈ Ioc 0 t, (field c (Z i)).passes (atQ i₀ (Z i) u) →
        (field c (Z i)).openTurn (atQ i₀ (Z i) t) ∧
        ∀ β, Polar β (i₀.endpoint (Z i)) (i₁.endpoint (revZ (Z i))) →
          Prefix ((field c (Z i)).D 1) β (atQ i₀ (Z i) t) →
          ∀ Q ∈ Icc (atQ i₀ (Z i) t) (atQ i₀ (Z i) u), (field c (Z i)).D 1 Q = 0 →
            Classified ((field c (Z i)).D 1) β (atQ i₀ (Z i) u) Q := by
  obtain ⟨H,T,ε,hε,he⟩ := s.increasing h hj hm
  obtain ⟨δ,hδ,hd⟩ := inside_interval (s.region i₀ i₁)
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  filter_upwards [he,hd] with i hi hh hz hm' t ht u hu ho
  have ha (r) (hr : r ∈ Icc u t) : r ∈ Ioo 0 (min ε δ) := ⟨hu.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
  have hr (r) (h' : r ∈ Icc u t) : Region i₀ i₁ (Z i) r :=
    hh r ⟨(ha r h').1,(lt_min_iff.mp (ha r h').2).2⟩ hm'
  have hs (r) (h' : r ∈ Icc u t) := hi r ⟨(ha r h').1,(lt_min_iff.mp (ha r h').2).1⟩
  refine ⟨Region.bracket hu.2 hr ho,?_⟩
  intro β hp hcut Q hQ hzero
  have hh' := build_span hz hu.2 hr hs ho hp hcut
  exact ⟨hh'.classify hQ hzero,hh'.directed_nonpos hQ hzero⟩

theorem Ratios.span [NeBot F] (s : Ratios F Z ρ p j r)
    (h : Match i₀ i₁) (hj : 0 < j) (hm : ScaledMixed F Z ρ i₀ i₁) :
    ∃ ε > 0, ∀ᶠ i in F, 0 < (Z i).1 → 0 < (zoom (Z i)).1.m →
      ∀ t ∈ Ioo 0 ε, ∀ u ∈ Ioc 0 t, (field c (Z i)).passes (atQ i₀ (Z i) u) →
        (field c (Z i)).openTurn (atQ i₀ (Z i) t) ∧
        ∀ β, Polar β (i₀.endpoint (Z i)) (i₁.endpoint (revZ (Z i))) →
          Prefix ((field c (Z i)).D 1) β (atQ i₀ (Z i) t) →
          ∀ Q ∈ Icc (atQ i₀ (Z i) t) (atQ i₀ (Z i) u), (field c (Z i)).D 1 Q = 0 →
            CriticalLast ((field c (Z i)).D 1) β (atQ i₀ (Z i) u) Q := by
  obtain ⟨ε,hε,he⟩ := s.span_full h hj hm
  refine ⟨ε,hε,?_⟩
  filter_upwards [he] with i hi hz hm' t ht u hu ho
  obtain ⟨ho',hc⟩ := hi hz hm' t ht u hu ho
  exact ⟨ho',fun β hp hcut Q hQ hzero => (hc β hp hcut Q hQ hzero).1⟩

end CrossZero.UpperArc.Peak
