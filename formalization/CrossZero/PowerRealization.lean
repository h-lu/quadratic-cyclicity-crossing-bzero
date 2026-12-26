module

public import CrossZero.PowerSlope
public import CrossZero.DriftFamily
public import CrossZero.ThreeBranches

@[expose] public section

/-! Simultaneous hyperbolic realization on an arbitrary finite
list of compact reference intervals, with the original x² coefficient
and the quadratic q² coefficient unchanged. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

namespace Params

theorem regularize_in {m : ℕ} {p : Params} {L R : Fin m → ℝ}
    (hr : ∀ i, 1/2 < L i ∧ L i < R i ∧ p.RegularB (L i) (R i) ∧ p.f (L i)*p.f (R i) < 0)
    (ho : ∀ i j, i < j → R i ≤ L j) :
    ∃ᶠ y in 𝓝 p.b, ∃ Q : Fin m → ℝ, Function.Injective Q ∧
      ∀ i, Q i ∈ Ioo (L i) (R i) ∧ (p.withB y).simpleRoot (Q i) := by
  have hs := ImplicitRoots.choose_simple (F := p.family) (y := p.b) Finset.univ L R
    (fun i _ => ⟨(hr i).2.1,(hr i).2.2.1.good,(hr i).2.2.2⟩)
  have he : ∀ᶠ y in 𝓝 p.b, ∀ i, (p.withB y).RegularB (L i) (R i) :=
    eventually_all.mpr fun i => (withB_cont p).continuousAt.eventually (hr i).2.2.1.eventually
  refine (hs.and_eventually he).mono ?_
  rintro y ⟨hy,hy'⟩
  choose x hx using fun i => simple_spec (hy i (Finset.mem_univ _)) (hy' i)
  have hm : StrictMono x := fun i j hij =>
    (hx i).1.2.trans_le ((ho i j hij).trans (hx j).1.1.le)
  exact ⟨x,hm.injective,fun i => ⟨(hx i).1,(hr i).1.trans (hx i).1.1,
    (hy' i _ (Ioo_subset_Icc_self (hx i).1)).1,(hx i).2.1.2.2,(hx i).2.2⟩⟩

end Params

namespace Power
variable {S : Data} {L R α b δ ε : ℝ} {G : Graphic}

def A (S : Data) (α b δ Q : ℝ) := moment S (V S Q) (damp S α b δ)

lemma signs (hl : Band S L) (hr : Band S R)
    (h : A S α b δ L * A S α b δ R < 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), (perturb S α b δ a).f L * (perturb S α b δ a).f R < 0 := by
  have hn := ne_of_lt h
  unfold A at h hn
  filter_upwards [split_sign hl (left_ne_zero_of_mul hn),
    split_sign hr (right_ne_zero_of_mul hn)] with a ha hb
  have hc := mul_pos_of_neg_of_neg ha hb
  rw [mul_mul_mul_comm] at hc
  exact ((mul_pos_iff.mp hc).resolve_left fun h' => h.not_ge h'.2.le).1

lemma ref_regularB (h : ∀ t ∈ Icc L R, Band S t) : (ref S).RegularB L R := by
  intro t ht
  have hu := ref_open (h t ht)
  have he := Params.openTurn.bSlope_eq (p := ref S) (y := 0) hu
  have hd := (Params.openTurn.family_smooth (p := ref S) (y := 0) hu).yderiv
  exact ⟨hu,he.trans_ne (hd.deriv.symm.trans_ne (b_transverse (h t ht)).ne)⟩

theorem realize_signs {m : ℕ} {L R : Fin m → ℝ}
    (ho : ∀ i j, i < j → R i ≤ L j)
    (h : ∀ i, L i < R i ∧ A S α b δ (L i)*A S α b δ (R i) < 0)
    (hc : ∀ i, ∀ t ∈ Icc (L i) (R i), Band S t ∧
      cycleHausdorffDist ((ref S).rootOrbit t) G < ε)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (ref S), P p) :
    ∃ p : Params, P p ∧ p.B = -S.d/2 ∧ p.k = -S.c ∧ Realizes p.field G m ε := by
  have ht : Tendsto (perturb S α b δ) (𝓝[>] 0) (𝓝 (ref S)) := by
    simpa only [perturb_zero] using ((perturb_smooth S α b δ).continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hclose : ∀ᶠ p in 𝓝 (ref S), ∀ i, ∀ t ∈ Icc (L i) (R i),
      p.root t → cycleHausdorffDist (p.rootOrbit t) G < ε := by
    refine eventually_all.mpr fun i => isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    obtain ⟨hb,hd⟩ := hc i t ht
    exact (ref_root hb).close_to (by linarith [hb.large]) (ref_open hb) hd
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, 1/2 < L i ∧ L i < R i ∧
      (perturb S α b δ a).RegularB (L i) (R i) ∧
      (perturb S α b δ a).f (L i)*(perturb S α b δ a).f (R i) < 0 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨hu,hs⟩ := h i
    have hl := (hc i _ (left_mem_Icc.mpr hu.le)).1
    have hr := (hc i _ (right_mem_Icc.mpr hu.le)).1
    filter_upwards [ht.eventually (ref_regularB (fun t ht => (hc i t ht).1)).eventually,
      signs hl hr hs] with a h₁ h₂
    exact ⟨by linarith [hl.large],hu,h₁,h₂⟩
  obtain ⟨a,ha,hp'⟩ :=
    (he.and (ht.eventually (eventually_eventually_nhds.mpr (hp.and hclose)))).exists
  let p := perturb S α b δ a
  have ht' : Tendsto p.withB (𝓝 p.b) (𝓝 p) := (Params.withB_cont p).tendsto p.b
  obtain ⟨y,⟨Q,hi,hq⟩,hP,hc'⟩ :=
    ((Params.regularize_in ha ho).and_eventually (ht'.eventually hp')).exists
  exact ⟨p.withB y,hP,rfl,rfl,_,Params.simpleRoot.injective hi (fun i => (hq i).2),
    fun i => ⟨(hq i).2.spec.1,(hq i).2.spec.2.1,
      hc' i _ (Ioo_subset_Icc_self (hq i).1) (hq i).2.root⟩⟩

end Power
end CrossZero
