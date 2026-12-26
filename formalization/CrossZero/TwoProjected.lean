module

public import CrossZero.MixedLimit

@[expose] public section

/-! Two simultaneous simple closing turns with B, k and α all prescribed.
The scales may approach either centre locus at completely different rates. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed

/-- Coordinates of a prescribed triple B,k,α. -/
def coords (x : Space) : Space := (x.2.1,gap x.1 x.2.1,x.2.2)

def chosen (x : Space) (b δ : ℝ) : Params := (x.1,x.2.1,x.2.2,b,δ)

lemma coords_limit : Tendsto coords (𝓝 0) (𝓝 0) := by
  have hg : ContinuousAt (fun x : Space => gain x.2.1) 0 :=
    gain_smooth.continuousAt.comp (f := fun x : Space => x.2.1) (x := 0) (by fun_prop)
  have h : ContinuousAt coords 0 := by unfold coords gap; fun_prop
  have ht := h.tendsto
  rwa [show coords 0 = 0 by ext <;> simp [coords,gap]] at ht

lemma chart_limit (K D : ℝ) : Tendsto (fun x => chart K D (coords x)) (𝓝 0) (𝓝 0) := by
  have hh := (chart_smooth K D).continuousAt.tendsto.comp coords_limit
  rwa [chart_zero] at hh

lemma gain_near :
    ∀ᶠ x : Space in 𝓝 0, 0 < 1+4*x.2.1 ∧ 0 < gain x.2.1 := by
  have hc : ContinuousAt (fun x : Space => x.2.1) 0 := by fun_prop
  exact ((continuousAt_const.add (hc.const_mul 4)).eventually
    (lt_mem_nhds (show 0 < 1+4*(0:Space).2.1 by norm_num))).and (hc.eventually gain_positive)

lemma prescribed (K D : ℝ) {x : Space} (hg : 0 < gain x.2.1) (b : ℝ) :
    (chart K D (coords x)).withB b = chosen x b (chart K D (coords x)).δ := by
  simp only [Params.withB,chosen,chart,coords,Params.δ,Params.B,Params.α,Params.k,gap,
    sub_add_cancel,mul_div_cancel_right₀ _ hg.ne']

theorem two_shots {M : ℝ} (hM : 64 ≤ M) {P : Params → Prop}
    (hp : ∀ᶠ p in 𝓝 (0:Params), P p) :
    ∀ᶠ x : Space in 𝓝 0, x.2.2 ≠ 0 → x.1 ≠ Bstar x.2.1 →
      ∃ b δ : ℝ, P (chosen x b δ) ∧ (chosen x b δ).SimpleShots 2 M ∧
        0 < x.2.2 * gap x.1 x.2.1 * δ := by
  obtain ⟨K,D,L,R,hl,hr,hd,hs⟩ := test_pair hM
  have ht := chart_limit K D
  filter_upwards [coords_limit.eventually hs,gain_near,
    ht.eventually (eventually_eventually_nhds.mpr hp),
    ht.eventually (Melnikov.zero_regularB (r := L) hM).eventually,
    ht.eventually (Melnikov.zero_regularB (r := R) (hM.trans hl.le)).eventually]
    with x hx hg he hl' hr' ha hb
  have hg' := gap_ne hg.1 hg.2 hb
  obtain ⟨h₁,h₂⟩ := hx ha hg'
  let p := chart K D (coords x)
  have hu : ∀ i : Fin 2, M ≤ ![M,L] i ∧ ![M,L] i < ![L,R] i ∧
      p.RegularB (![M,L] i) (![L,R] i) ∧ p.f (![M,L] i)*p.f (![L,R] i) < 0 := by
    intro i
    fin_cases i
    · exact ⟨le_rfl,hl,hl',h₁⟩
    exact ⟨hl.le,hr,hr',h₂⟩
  have ho : ∀ i j : Fin 2, i < j → ![L,R] i ≤ ![M,L] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact False.elim (by revert hij; decide)
  have hu' : ∀ᶠ b in 𝓝 p.b, P (p.withB b) :=
    (Params.withB_cont p).continuousAt.eventually he
  obtain ⟨b,hs',hp'⟩ := ((Params.regularize hu ho).and_eventually hu').exists
  have hδ : p.δ = x.2.2 * gap x.1 x.2.1 * D := rfl
  refine ⟨b,p.δ,?_,?_,?_⟩
  · rwa [← prescribed K D hg.2 b]
  · rwa [← prescribed K D hg.2 b]
  rw [hδ,← mul_assoc,← sq]
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero ha hg')) hd

end CrossZero.Mixed
