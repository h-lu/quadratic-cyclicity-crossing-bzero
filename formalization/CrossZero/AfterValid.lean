module

public import CrossZero.AfterLabel
public import CrossZero.DoubleChain

@[expose] public section

/-! A single horizontal chart at all limiting feet with reciprocal
angle in [0,1]. Nearby cuts use the whole segment of valid states. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

def strip (b : Chart K n) (c : ℝ) :=
  ∀ e ∈ Icc (0:ℝ) 1, ∀ᶠ x in 𝓝 (c,atFoot (baseP,e),(0:ℝ)), b.Valid x

lemma strips {R : ℝ} (b : Chart (outer R) n) (hR : 1 ≤ R) (hp : ‖baseP‖ < R) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), strip b c := by
  unfold strip
  apply Peak.on_segment
  intro e he
  have hv : atFoot (baseP,e) ∈ interior (outer R) := by
    apply Horizontal.inner
    rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
    refine max_le hp.le (max_le ?_ ?_)
    · simp only [atFoot,baseP,ref,m_limit,zero_mul,norm_zero]
      linarith
    · change ‖(1:ℝ)/(1+e)‖ ≤ R
      have hh := he.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans hR
  have ht : Tendsto (fun y : Plane => (y.1,atFoot (baseP,y.2),(0:ℝ))) (𝓝[>] (0:ℝ) ×ˢ 𝓝 e)
      (𝓝 ((0:ℝ),atFoot (baseP,e),(0:ℝ))) :=
    ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).comp tendsto_fst).prodMk_nhds
      ((((foot_c (r := 1) (x := (baseP,e)) (by change 1+e ≠ 0;linarith [he.1])).continuousAt.tendsto).comp
        (tendsto_const_nhds.prodMk_nhds tendsto_snd)).prodMk_nhds tendsto_const_nhds)
  exact ht.eventually (eventually_eventually_nhds.mpr (b.valid_at hv))

lemma strip.near (h : strip b c) (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) :
    ∀ᶠ y : Plane in 𝓝 (e,e), (∀ᶠ x in 𝓝 (image c a y.1 y.2), b.Valid x) ∧
      rangeOK b c a y.1 y.2 := by
  have hi := h e (Ico_subset_Icc_self he)
  rw [← image_end c ha he.2] at hi
  have ht := (image_c c ha he 1).continuousAt
  refine (ht.eventually (eventually_eventually_nhds.mpr hi)).and ?_
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hi)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hd,fun y hy t hm => hh (y := (y.1,t)) ?_⟩
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at hy ⊢
  exact ⟨hy.1,by constructor <;> linarith [hy.1.1,hy.2.2,hm.1,hm.2]⟩

end CrossZero.UpperArc.Double.After
