module

public import CrossZero.PoleProfile
public import CrossZero.EquatorNumerator

@[expose] public section

/-! A regular and a singular leg for one upper turn. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}

structure Shot (w : Weight b (N+1)) (c v a l : ℝ) (J : ℕ) where
  e : Root c a l
  u : Branch e
  f : u.Profile b v J
  power : 0 < J
  order : 30 < (J:ℝ)*u.expo (ref a)
  station : Station w c v a 1

theorem shots {b : Chart (outer M) (8+1)} (w : Weight b (N+1))
    (hM : 1 ≤ M) (hp : ‖ref a‖ < M) (h : Large a l) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ J : ℕ in atTop, ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Shot w c v a l J) := by
  filter_upwards [w.valid (Nat.succ_pos _) hM hp,
    Section.at_line_end b hM hp h.pos,self_mem_nhdsWithin] with c hw he hc
  obtain ⟨out,hout,ε,hε,hv⟩ := hw
  obtain ⟨e⟩ := root c h
  obtain ⟨u⟩ := branch e
  have hr : 0 < u.rate (center a) := u.rate0.trans_gt h.exponent
  filter_upwards [Ramified.choose_power (r := u.rate) (p := ref a) hr] with J hj
  filter_upwards [u.profile le_rfl hc hj.1 hj.2 he,Ioo_mem_nhdsGT hε] with v hf hv'
  exact ⟨⟨e,u,hf.some,hj.1,hj.2,out,hout,ε,Ioo_subset_Ioc_self hv',hv⟩⟩

theorem pair (ha : 2 < a) (N : ℕ) :
    ∃ M : ℝ, Fits M a 1 ∧ ∃ b : Chart (outer M) (8+1), ∃ w : Weight b (N+1),
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ J : ℕ in atTop, ∀ᶠ v in 𝓝[>] (0:ℝ),
      ∃ _f : Leg w c v a, ∃ l, Nonempty (Shot w c v (-a) l J) := by
  let M := max ‖ref a‖ ‖ref (-a)‖ + 1
  have h₁ : ‖ref a‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖ref (-a)‖ < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hM : 1 ≤ M := by
    unfold M
    linarith [norm_nonneg (ref a),le_max_left ‖ref a‖ ‖ref (-a)‖]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (8+1)
  obtain ⟨w⟩ := Horizontal.weight b hk (N+1)
  obtain ⟨l,hl⟩ := large (neg_lt_neg ha)
  refine ⟨M,⟨hM,h₁,h₂⟩,b,w,?_⟩
  filter_upwards [legs w hM h₁ (by linarith),shots w hM h₂ hl] with c hf hg
  filter_upwards [hg] with J hh
  filter_upwards [hf,hh] with v h₁ h₂
  exact ⟨h₁.some,l,h₂⟩

end CrossZero.UpperArc.Pole
