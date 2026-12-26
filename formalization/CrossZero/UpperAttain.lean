module

public import CrossZero.UpperBand
public import CrossZero.UpperSigns
public import CrossZero.DiagonalSharp

@[expose] public section

/-! Realization at a fixed pair (B,k) with α still zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Power.Upper
open Melnikov.Base

variable {S : Data} {M L D : ℝ}

theorem resolve {m : ℕ} {L R : Fin m → ℝ} {α b δ : ℝ}
    (hsad : Saddle S M) (ho : ∀ i j, i < j → R i ≤ L j)
    (h : ∀ i, M ≤ L i ∧ L i < R i ∧ R i < S.U ∧
      A S α b δ (L i)*A S α b δ (R i) < 0)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (ref S), P p) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ y : ℝ, P ((perturb S α b δ a).withB y) ∧
      ((perturb S α b δ a).withB y).SimpleShots m M := by
  have ht : Tendsto (perturb S α b δ) (𝓝[>] 0) (𝓝 (ref S)) := by
    simpa only [perturb_zero] using ((perturb_smooth S α b δ).continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, M ≤ L i ∧ L i < R i ∧
      (perturb S α b δ a).RegularB (L i) (R i) ∧
      (perturb S α b δ a).f (L i)*(perturb S α b δ a).f (R i) < 0 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨hm,hu,hr,hs⟩ := h i
    have hb (q) (hq : q ∈ Icc (L i) (R i)) :=
      hsad.band (hm.trans hq.1) (hq.2.trans_lt hr)
    filter_upwards [ht.eventually (ref_regularB hb).eventually,
      signs (hb _ (left_mem_Icc.mpr hu.le)) (hb _ (right_mem_Icc.mpr hu.le)) hs] with a h₁ h₂
    exact ⟨hm,hu,h₁,h₂⟩
  filter_upwards [he,ht.eventually (eventually_eventually_nhds.mpr hp)] with a ha hp'
  let p := perturb S α b δ a
  have ht' : Tendsto p.withB (𝓝 p.b) (𝓝 p) := (Params.withB_cont p).tendsto p.b
  obtain ⟨y,hy,hP⟩ := ((Params.regularize ha ho).and_eventually (ht'.eventually hp')).exists
  exact ⟨y,hP,hy⟩

theorem attain (h : Saddle S M) (hl : M < L) (hu : L < S.U)
    (hp : 0 < D) (hd : D ≤ 1) (hm : velocity (ref S) D M < 0) (hn : 0 < velocity (ref S) D L)
    {P : Params → Prop} (hv : ∀ᶠ p in 𝓝 (ref S), P p) :
    ∃ b δ : ℝ, 0 < δ ∧ P ((ref S).B,(ref S).k,0,b,δ) ∧
      Params.SimpleShots ((ref S).B,(ref S).k,0,b,δ) 2 M := by
  obtain ⟨E,Q,R,he,hQ,hR,hU,h₁,h₂,h₃⟩ := three_signs h hl hu hp hd hm hn
  have hi : ∀ i j : Fin 2, i < j → ![Q,R] i ≤ ![M,Q] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact False.elim (by revert hij; decide)
  have hs (i : Fin 2) : M ≤ ![M,Q] i ∧ ![M,Q] i < ![Q,R] i ∧ ![Q,R] i < S.U ∧
      A S 0 1 E (![M,Q] i)*A S 0 1 E (![Q,R] i) < 0 := by
    fin_cases i
    · exact ⟨le_rfl,hQ,hR.trans hU,mul_neg_of_pos_of_neg h₁ h₂⟩
    exact ⟨hQ.le,hR,hU,mul_neg_of_neg_of_pos h₂ h₃⟩
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,b,hb⟩ := (hpos.and (resolve h hi hs hv)).exists
  refine ⟨b,a*E,mul_pos ha he,?_⟩
  simpa only [Params.withB,perturb,ref,Params.B,Params.k,Params.α,Params.δ,mul_zero] using hb

def base (x : ℝ × ℝ) : Params := (x.1,x.2,0,0,0)

lemma base_limit : Tendsto base (𝓝 0) (𝓝 0) :=
  (show Continuous base by unfold base; fun_prop).tendsto 0

lemma large_saddle (hm : 1024 ≤ M) (hl : M < L) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      ∃ S, Saddle S M ∧ L < S.U ∧ ref S = base x := by
  have hk : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  have hb : Tendsto (fun x : ℝ × ℝ => -2*x.1) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ × ℝ => -2*x.1) by fun_prop).tendsto 0
  have hc : ∀ᶠ k in 𝓝 (0:ℝ), -k*M < 1/4 ∧ 0 < 1+4*k := by
    have hc₁ : Continuous (fun k : ℝ => -k*M) := by fun_prop
    have hc₂ : Continuous (fun k : ℝ => 1+4*k) := by fun_prop
    exact (hc₁.continuousAt.eventually (gt_mem_nhds (by norm_num))).and
      (hc₂.continuousAt.eventually (lt_mem_nhds (by norm_num)))
  filter_upwards [hk.eventually (eventually_nhdsWithin_iff.mp
    (top_tendsto.eventually (eventually_gt_atTop L))),hk.eventually hc,
    hb.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one),
    hb.eventually (power_bounds M)] with x ht hc' hd hw hx hs
  obtain ⟨S,h,he,hp⟩ := saddle_exists hm hx (hl.trans (ht hx)) hc'.2 hd hs hc'.1 hw
  exact ⟨S,h,(ht hx).trans_eq he.symm,hp⟩

theorem two_shots (hm : 1024 ≤ M) {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (0:Params), P p) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 → Bstar x.2 < x.1 →
      ∃ b δ : ℝ, 0 < δ ∧ P (x.1,x.2,0,b,δ) ∧ Params.SimpleShots (x.1,x.2,0,b,δ) 2 M := by
  have hM : 64 ≤ M := by linarith
  let D := Melnikov.floorQ M/2
  have hd : 0 < D := half_pos (Melnikov.floor_pos M)
  have hd' : D ≤ 1 := by unfold D; linarith [Melnikov.floor_lt (by linarith : 1 < M)]
  obtain ⟨L,hl,hv⟩ := ((eventually_gt_atTop M).and (velocity_pos hd)).exists
  have he := velocity_neg (D := D) hM le_rfl
  have hm' := (velocity_cont (open_zero hM) D).eventually (gt_mem_nhds he)
  have hl' := (velocity_cont (open_zero (hM.trans hl.le)) D).eventually (lt_mem_nhds hv)
  filter_upwards [large_saddle hm hl,base_limit.eventually hm',base_limit.eventually hl',
    base_limit.eventually (eventually_eventually_nhds.mpr hp)] with x hs h₁ h₂ hp' hk hb
  obtain ⟨S,h,hu,hp''⟩ := hs hk hb
  rw [← hp''] at h₁ h₂ hp'
  have hh := attain h hl hu hd hd' h₁ h₂ hp'
  rw [hp''] at hh
  exact hh

end CrossZero.Power.Upper
