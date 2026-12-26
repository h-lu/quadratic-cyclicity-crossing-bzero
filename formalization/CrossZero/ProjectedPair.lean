module

public import CrossZero.UpperAttain

@[expose] public section

/-! All projected rows up to two cycles, for arbitrary sequences of
prescribed triples and with no restriction on the order of the rows. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed

def capTwo (x : Space) : ℕ := min 2 (bound x.1 x.2.1 x.2.2)

lemma thin_gap :
    ∀ᶠ x : Space in 𝓝 0, 0 < x.1 → x.2.1 < kInf x.1 x.2.2 → Bstar x.2.1 < x.1 := by
  let g : Space → ℝ := fun x =>
    (1+x.1)*x.2.2^2 / ((1-x.1)*(1+2*x.1)^2) - gain x.2.1
  have hg : ContinuousAt (fun x : Space => gain x.2.1) 0 :=
    gain_smooth.continuousAt.comp (f := fun x : Space => x.2.1) (x := 0) (by fun_prop)
  have hc : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have h₀ : g 0 < 0 := by norm_num [g,gain_zero]
  filter_upwards [gain_near,hc.eventually (gt_mem_nhds h₀)] with x hx hh hb hk
  apply lt_of_mul_lt_mul_right _ hx.2.le
  rw [star_mul hx.1]
  apply hk.trans
  rw [kInf,mul_assoc,mul_div_assoc]
  exact mul_lt_mul_of_pos_left (sub_neg.mp hh) hb

lemma cap_eq {x : Space} (h : 0 < x.1 → x.2.1 < kInf x.1 x.2.2 → Bstar x.2.1 < x.1)
    (hn : ¬(x.2.2 = 0 ∧ x.2.1 < 0 ∧ Bstar x.2.1 < x.1)) :
    capTwo x = guaranteed x := by
  unfold capTwo guaranteed bound
  split_ifs <;> first | rfl | grind

lemma fourth_eq {B k : ℝ} (hk : k < 0) (hs : Bstar k < B) :
    capTwo (B,k,0) = 2 := by simp [capTwo,bound,hk,hs]

theorem first_two {M : ℝ} (hM : 1024 ≤ M) {P : Params → Prop}
    (hp : ∀ᶠ p in 𝓝 (0:Params), P p) :
    ∀ᶠ x : Space in 𝓝 0, ∃ b δ : ℝ, P (chosen x b δ) ∧
      (chosen x b δ).SimpleShots (capTwo x) M ∧ δ ≠ 0 := by
  have ht : Tendsto (fun x : Space => (x.1,x.2.1)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun x : Space => (x.1,x.2.1)) by fun_prop).tendsto 0
  filter_upwards [thin_gap,finite_shots (by linarith : 64 ≤ M) hp,
    ht.eventually (Power.Upper.two_shots hM hp)] with x ht' h₁ h₂
  by_cases hn : x.2.2 = 0 ∧ x.2.1 < 0 ∧ Bstar x.2.1 < x.1
  · obtain ⟨b,δ,hd,hp',hs⟩ := h₂ hn.2.1 hn.2.2
    rcases x with ⟨B,k,a⟩
    change a = 0 ∧ k < 0 ∧ Bstar k < B at hn
    rw [hn.1,fourth_eq hn.2.1 hn.2.2]
    exact ⟨b,δ,hp',hs,hd.ne'⟩
  rwa [cap_eq ht' hn]

theorem pair_reaches {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0:Space), ∃ b δ, reaches capTwo x ε b δ := by
  obtain ⟨M,_,hv⟩ := Params.realizes_of_simple hε
  filter_upwards [first_two (le_max_left 1024 M) ((small_free hε).and hv)] with x hx
  obtain ⟨b,δ,⟨⟨hb,hd⟩,hr⟩,⟨Q,hi,hq⟩,_⟩ := hx
  exact ⟨b,δ,hb,hd,hr _ ⟨Q,hi,fun i => ⟨(le_max_right _ _).trans_lt (hq i).1,(hq i).2⟩⟩⟩

theorem pair_sequence {B k α : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hk : Tendsto k atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0)) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
        H (min 2 (bound (B j) (k j) (α j))) ε :=
  along (x := fun j => (B j,k j,α j)) (m := capTwo)
    fun _ hε => (hB.prodMk_nhds (hk.prodMk_nhds ha)).eventually (pair_reaches hε)

theorem sharp_below_three {B k α : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hk : Tendsto k atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, bound (B j) (k j) (α j) ≤ 2) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
        H (bound (B j) (k j) (α j)) ε := by
  obtain ⟨b,δ,hb,hd,he⟩ := pair_sequence hB hk ha
  refine ⟨b,δ,hb,hd,fun ε hε => ?_⟩
  filter_upwards [he ε hε,h] with j hj hj'
  rwa [min_eq_right hj'] at hj

end CrossZero.Mixed
