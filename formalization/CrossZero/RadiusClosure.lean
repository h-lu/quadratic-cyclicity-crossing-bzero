module

public import CrossZero.RadiusTransport

@[expose] public section

/-! Fixed-coefficient approximation of the even boundary. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def Approximable (ρ : ℝ) (W : QuadField) := ∀ P : QuadField → Prop, (∀ᶠ X in 𝓝 W, P X) →
  ∃ X, X.p20 = W.p20 ∧ P X ∧ Realizes X H 3 ρ

lemma approximable {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ x : ℝ × Z in 𝓝 (0,z₀),
    0 < x.1 → psi x.1 x.2 = 0 → Approximable ρ (sym x.1 x.2) := by
  have h₁ : Tendsto (fun x : ℝ × Z => x.2) (𝓝 (0,z₀)) (𝓝 z₀) :=
    continuous_snd.tendsto ((0:ℝ),z₀)
  have h₂ : Tendsto (fun x : ℝ × Z => ((coeff x.1 x.2).B,(coeff x.1 x.2).k))
      (𝓝 (0,z₀)) (𝓝 0) :=
    coeff_limit.fst_nhds.prodMk_nhds coeff_limit.snd_nhds.fst_nhds
  filter_upwards [h₂.eventually (boundary_sharp (half_pos hr)),
    (h₁.prodMk_nhds coeff_limit).eventually (eventually_eventually_nhds.mpr (pull_near hr)),
    good_sym] with x hs ht hg hb hv
  intro P hp
  let p := coeff x.1 x.2
  have hP : ∀ᶠ q in 𝓝 p, P (pull x.2 q) := by
    have he : pull x.2 p = sym x.1 x.2 := sym_pull hg.1 _
    rw [← he] at hp
    exact ((pull_cont x.2).tendsto p).eventually hp
  have hQ : ∀ᶠ q in 𝓝 p, Realizes q.field H 3 (ρ/2) → Realizes (pull x.2 q) H 3 ρ := by
    have hu : Tendsto (fun q : Params => (x.2,q)) (𝓝 p) (𝓝 (x.2,p)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact hu.eventually ht
  obtain ⟨hB,hk⟩ := on_boundary hg.1 hb hv
  obtain ⟨q,hq,⟨hP',hQ'⟩,hr'⟩ := hs hB hk _ (hP.and hQ)
  refine ⟨pull x.2 q,?_,hP',hQ' hr'⟩
  rw [pull_p20 hg.1,hq]
  exact mul_div_cancel₀ _ hg.1.1.ne'

end CrossZero.Radius
