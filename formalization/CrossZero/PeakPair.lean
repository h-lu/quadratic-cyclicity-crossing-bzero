module

public import CrossZero.PeakProfile

@[expose] public section

/-! Both shots use the same power and the same physical turning point.
When the limiting trace is zero we use identical extensions off the passage domain. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {a c v M : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)}

lemma Cap.unique (e e' : Cap c a) : e.E =ᶠ[𝓝 (ref a)] e'.E := by
  have h : Tendsto (fun p => (p,e.E p-e'.E p)) (𝓝 (ref a)) (𝓝 (ref a,0)) := by
    simpa [e.atRef,e'.atRef] using
      (continuousAt_id.prodMk (e.smooth.continuousAt.sub e'.smooth.continuousAt)).tendsto
  filter_upwards [h.eventually e.laws,e'.equilibrium] with p hp he
  have hz := hp.2.2.2
  have hp' := hp.2.2.1
  rw [Cap.height,sub_sub_cancel,he] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hp'.ne')

lemma Cap.reflect (e : Cap c a) (e' : Cap c (-a)) :
    ∀ᶠ p in 𝓝 (ref a), e'.E p.flip = e.E p := by
  have h : Tendsto Settings.flip (𝓝 (ref a)) (𝓝 (ref (-a))) := by
    simpa using (Settings.flip_c (n := 1)).continuous.tendsto (ref a)
  filter_upwards [h.eventually (e'.unique e.rev)] with p hp
  simpa [rev] using hp

structure Shot (w : Weight b (N+1)) (c v a : ℝ) (J : ℕ) where
  e : Cap c a
  u : Frame e
  f : u.Profile b v J
  power : 0 < J
  order : 30 < (J:ℝ)*u.rate (tip a)
  ε : ℝ
  level : v ∈ Ioc 0 ε
  exit : Exit b c (ref a)
  norm : 0 < w.normValue c (ref a)
  valid : ∀ᶠ p in 𝓝 (ref a), 0 < p.m → w.Valid c p ε

theorem shots {b : Chart (outer M) (n+1)} (w : Weight b (N+1))
    (hn : 8 ≤ n) (hM : 1 ≤ M) (hp : ‖ref a‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ J : ℕ in atTop, ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Shot w c v a J) := by
  filter_upwards [w.valid (Nat.succ_pos _) hM hp,
    Section.at_line_end b hM hp (pos_pos (-a)),self_mem_nhdsWithin] with c hw he hc
  obtain ⟨out,hout,ε,hε,hv⟩ := hw
  obtain ⟨e⟩ := cap c a
  obtain ⟨u⟩ := frame e
  have hr : 0 < u.rate (tip a) := u.rate0.trans_gt (div_pos (pos_pos _) (pos_pos _))
  filter_upwards [Ramified.choose_power (r := u.rate) (p := ref a) hr] with J hj
  filter_upwards [u.profile hn hc hj.1 hj.2 he,Ioo_mem_nhdsGT hε] with v hf hv'
  exact ⟨⟨e,u,hf.some,hj.1,hj.2,ε,Ioo_subset_Ioc_self hv',out,hout,hv⟩⟩

def Match (f : Shot w c v a J) (g : Shot w c v (-a) J) := a = 0 →
  f.f.star = g.f.star ∧ f.f.A = g.f.A ∧ f.u.expo = g.u.expo

lemma match_exists (h₁ : Nonempty (Shot w c v a J)) (h₂ : Nonempty (Shot w c v (-a) J)) :
    ∃ f : Shot w c v a J, ∃ g : Shot w c v (-a) J, Match f g := by
  by_cases h : a = 0
  · subst a
    obtain ⟨f⟩ := h₁
    have hh : ∀ a' : ℝ, a' = 0 → ∃ g : Shot w c v a' J,
        f.f.star = g.f.star ∧ f.f.A = g.f.A ∧ f.u.expo = g.u.expo := by
      rintro _ rfl
      exact ⟨f,rfl,rfl,rfl⟩
    obtain ⟨g,hg⟩ := hh _ neg_zero
    exact ⟨f,g,fun _ => hg⟩
  exact ⟨h₁.some,h₂.some,fun hz => (h hz).elim⟩

theorem pair (a : ℝ) (N : ℕ) :
    ∃ M : ℝ, Fits M a (-1) ∧ ∃ b : Chart (outer M) (8+1), ∃ w : Weight b (N+1),
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ J : ℕ in atTop, ∀ᶠ v in 𝓝[>] (0:ℝ),
      ∃ f : Shot w c v a J, ∃ g : Shot w c v (-a) J, Match f g := by
  let M := max ‖ref a‖ ‖ref (-a)‖ + 1
  have h₁ : ‖ref a‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖ref (-a)‖ < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hM : 1 ≤ M := by
    unfold M
    linarith [norm_nonneg (ref a),le_max_left ‖ref a‖ ‖ref (-a)‖]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (8+1)
  obtain ⟨w⟩ := Horizontal.weight b hk (N+1)
  refine ⟨M,⟨hM,h₁,h₂⟩,b,w,?_⟩
  filter_upwards [shots w le_rfl hM h₁,shots w le_rfl hM h₂] with c hf hg
  filter_upwards [hf,hg] with J hf hg
  filter_upwards [hf,hg] with v hf hg
  exact match_exists hf hg

end CrossZero.UpperArc.Peak
