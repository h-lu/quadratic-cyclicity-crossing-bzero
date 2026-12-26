module

public import CrossZero.DriftFamily

@[expose] public section

/-! Passing from sign changes of the first variation to actual
hyperbolic cycles of one field with its x² coefficient fixed at zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

namespace Params
open ImplicitRoots

theorem regularize {m : ℕ} {M : ℝ} {p : Params} {L R : Fin m → ℝ}
    (hr : ∀ i, M ≤ L i ∧ L i < R i ∧ p.RegularB (L i) (R i) ∧ p.f (L i)*p.f (R i) < 0)
    (ho : ∀ i j, i < j → R i ≤ L j) :
    ∃ᶠ y in 𝓝 p.b, (p.withB y).SimpleShots m M := by
  have hs := choose_simple (F := p.family) (y := p.b) Finset.univ L R
    (fun i _ => ⟨(hr i).2.1,(hr i).2.2.1.good,(hr i).2.2.2⟩)
  have he : ∀ᶠ y in 𝓝 p.b, ∀ i, (p.withB y).RegularB (L i) (R i) :=
    eventually_all.mpr fun i => (withB_cont p).continuousAt.eventually (hr i).2.2.1.eventually
  refine (hs.and_eventually he).mono ?_
  rintro y ⟨hy,hy'⟩
  choose x hx using fun i => simple_spec (hy i (Finset.mem_univ _)) (hy' i)
  have hm : StrictMono x := fun i j hij =>
    (hx i).1.2.trans_le ((ho i j hij).trans (hx j).1.1.le)
  exact ⟨x,hm.injective,fun i => ⟨(hr i).1.trans_lt (hx i).1.1,(hx i).2⟩⟩

end Params

namespace Melnikov

def A (S α b δ Q : ℝ) := moment S (V S Q) (damp α b δ)

variable {S α b δ L R M : ℝ}

lemma signs (hl : 64 ≤ L) (hu : L < R) (hr : R < S)
    (h : A S α b δ L * A S α b δ R < 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), (perturb S α b δ a).f L * (perturb S α b δ a).f R < 0 := by
  have hn := ne_of_lt h
  unfold A at h hn
  filter_upwards [split_sign hl (hu.trans hr) (left_ne_zero_of_mul hn),
    split_sign (hl.trans hu.le) hr (right_ne_zero_of_mul hn)] with a ha hb
  have hc := mul_pos_of_neg_of_neg ha hb
  rw [mul_mul_mul_comm] at hc
  exact ((mul_pos_iff.mp hc).resolve_left fun h' => h.not_ge h'.2.le).1

theorem realize_signs {m : ℕ} {L R : Fin m → ℝ}
    (hl : 64 ≤ M) (ho : ∀ i j, i < j → R i ≤ L j)
    (h : ∀ i, M ≤ L i ∧ L i < R i ∧ R i < S ∧
      A S α b δ (L i)*A S α b δ (R i) < 0)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (ref S), P p) :
    ∃ p : Params, P p ∧ p.B = 0 ∧ p.k = -c S ∧ p.SimpleShots m M := by
  have ht : Tendsto (perturb S α b δ) (𝓝[>] 0) (𝓝 (ref S)) := by
    simpa only [perturb_zero] using ((perturb_smooth S α b δ).continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, M ≤ L i ∧ L i < R i ∧
      (perturb S α b δ a).RegularB (L i) (R i) ∧
      (perturb S α b δ a).f (L i)*(perturb S α b δ a).f (R i) < 0 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨hm,hu,hr,hs⟩ := h i
    filter_upwards [ht.eventually (ref_regularB (hl.trans hm) hr).eventually,
      signs (hl.trans hm) hu hr hs] with a h₁ h₂
    exact ⟨hm,hu,h₁,h₂⟩
  obtain ⟨a,ha,hp'⟩ := (he.and (ht.eventually (eventually_eventually_nhds.mpr hp))).exists
  let p := perturb S α b δ a
  have ht' : Tendsto p.withB (𝓝 p.b) (𝓝 p) := (Params.withB_cont p).tendsto p.b
  obtain ⟨y,hy,hP⟩ := ((Params.regularize ha ho).and_eventually (ht'.eventually hp')).exists
  exact ⟨p.withB y,hP,rfl,rfl,hy⟩

theorem realize_three {x₀ x₁ x₂ x₃ : ℝ} (hl : 64 ≤ M)
    (h₀ : M ≤ x₀) (h₁ : x₀ < x₁) (h₂ : x₁ < x₂) (h₃ : x₂ < x₃) (hs : x₃ < S)
    (hz₀ : A S α b δ x₀ < 0) (hz₁ : 0 < A S α b δ x₁)
    (hz₂ : A S α b δ x₂ < 0) (hz₃ : 0 < A S α b δ x₃)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (ref S), P p) :
    ∃ p : Params, P p ∧ p.B = 0 ∧ p.k = -c S ∧ p.SimpleShots 3 M := by
  refine realize_signs (L := ![x₀,x₁,x₂]) (R := ![x₁,x₂,x₃])
    (α := α) (b := b) (δ := δ) hl ?_ ?_ hp
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact h₂.le | exact False.elim (by revert hij; decide)
  · intro i
    fin_cases i
    · exact ⟨h₀,h₁,h₂.trans (h₃.trans hs),mul_neg_of_neg_of_pos hz₀ hz₁⟩
    · exact ⟨h₀.trans h₁.le,h₂,h₃.trans hs,mul_neg_of_pos_of_neg hz₁ hz₂⟩
    · exact ⟨h₀.trans (h₁.trans h₂).le,h₃,hs,mul_neg_of_neg_of_pos hz₂ hz₃⟩

end Melnikov
end CrossZero
